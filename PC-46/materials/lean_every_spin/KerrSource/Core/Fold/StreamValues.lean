import KerrSource.Core.Fold.Contraction

/-! # The fold equations: values of `s = y χ` and its derivatives -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## `s = y χ` under a homomorphism -/

section sval

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

theorem sval (φ : A →ₐ[ℝ] B) (D D' : A → A) (h1 : ∀ x y, D (x * y) = D x * y + x * D y) (h1' : ∀ x y, D' (x * y) = D' x * y + x * D' y)
    (h2 : ∀ x y, D (x + y) = D x + D y) (h2' : ∀ x y, D' (x + y) = D' x + D' y) (h3 : ∀ (r : ℝ) x, D (r • x) = r • D x)
    (h3' : ∀ (r : ℝ) x, D' (r • x) = r • D' x) (z n χ s : A) (z1 : D z = z) (z2 : D n = 0) (z3 : D' z = 0) (z4 : D' n = n)
    (hs : s = ((-1 / 4 : ℝ) • (z - n) ^ 2) * χ) :
    4 * φ s = -((φ z - φ n) ^ 2 * φ χ) ∧ 4 * φ (D s) = -(2 * (φ z - φ n) * φ z * φ χ + (φ z - φ n) ^ 2 * φ (D χ)) ∧
    4 * φ (D' s) = 2 * (φ z - φ n) * φ n * φ χ - (φ z - φ n) ^ 2 * φ (D' χ) ∧
    4 * φ (D' (D' s)) = 2 * (-(φ n * φ n) + (φ z - φ n) * φ n) * φ χ + 4 * (φ z - φ n) * φ n * φ (D' χ) - (φ z - φ n) ^ 2 * φ (D' (D' χ)) ∧
    4 * φ (D (D' s)) = 2 * φ z * φ n * φ χ + 2 * (φ z - φ n) * φ n * φ (D χ) - 2 * (φ z - φ n) * φ z * φ (D' χ) - (φ z - φ n) ^ 2 * φ (D (D' χ)) := by
  have hs' : s = (-1 / 4 : ℝ) • ((z + (-1 : ℝ) • n) * ((z + (-1 : ℝ) • n) * χ)) := by
    rw [hs, neg_one_smul, smul_mul_assoc]; congr 1; ring
  have q : algebraMap ℝ B (-1 / 4) * 4 = -1 := by rw [← map_ofNat (algebraMap ℝ B) 4, ← map_mul]; norm_num
  have d0 : D (0 : A) = 0 := by have := h3 0 0; simpa using this
  have d0' : D' (0 : A) = 0 := by have := h3' 0 0; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hs'] <;>
    (try simp only [h1, h1', h2, h2', h3, h3', z1, z2, z3, z4, d0, d0', smul_zero, add_zero, zero_add]) <;>
    simp only [map_smul, map_mul, map_add, neg_one_smul, map_neg, map_zero] <;>
    simp only [Algebra.smul_def]
  · linear_combination ((φ z - φ n) ^ 2 * φ χ) * q
  · linear_combination (2 * (φ z - φ n) * φ z * φ χ + (φ z - φ n) ^ 2 * φ (D χ)) * q
  · linear_combination (-(2 * (φ z - φ n) * φ n * φ χ - (φ z - φ n) ^ 2 * φ (D' χ))) * q
  · linear_combination (-(2 * (-(φ n * φ n) + (φ z - φ n) * φ n) * φ χ + 4 * (φ z - φ n) * φ n * φ (D' χ) - (φ z - φ n) ^ 2 * φ (D' (D' χ)))) * q
  · linear_combination (-(2 * φ z * φ n * φ χ + 2 * (φ z - φ n) * φ n * φ (D χ) - 2 * (φ z - φ n) * φ z * φ (D' χ) - (φ z - φ n) ^ 2 * φ (D (D' χ)))) * q

end sval

/-! ## `mc V` on formal series -/

theorem mcV_mul (F G : Mu Fld) : mc V (F * G) = mc V F * G + F * mc V G := by
  ext k : 1
  simp only [coeff_mc, map_add, PowerSeries.coeff_mul, map_sum, V_mul, Finset.sum_add_distrib]
theorem mcVb_mul (F G : Mu Fld) : mc Vb (F * G) = mc Vb F * G + F * mc Vb G := by
  ext k : 1
  simp only [coeff_mc, map_add, PowerSeries.coeff_mul, map_sum, Vb_mul, Finset.sum_add_distrib]
theorem mc_K0 (D : Fld →ₗ[ℝ] Fld) (x : Fld) : mc D (K0 x) = K0 (D x) := by
  ext k : 1
  rw [coeff_mc, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs
  · rfl
  · exact map_zero D
theorem mcVb_eq (F : Mu Fld) : mc Vb F = K0 et * mc Dn F := by
  ext k : 1
  rw [coeff_mc, PowerSeries.coeff_C_mul, coeff_mc, Vb_eq]
theorem K0_smul (r : ℝ) (x : Fld) : K0 (r • x) = r • K0 x := by
  ext k : 1
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs
  · rfl
  · exact (smul_zero r).symm
theorem s_eq (w : St) : w.s = ((-1 / 4 : ℝ) • (K0 ze - K0 et) ^ 2) * w.ch := by
  have h : K0 ((ze - et) ^ 2) = (K0 ze - K0 et) ^ 2 := by
    show PowerSeries.C _ = (PowerSeries.C _ - PowerSeries.C _) ^ 2; rw [map_pow, map_sub]
  unfold St.s yF; rw [K0_smul, h]

section evs

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem ev_gen (z n : B) : evF z n ze = z ∧ evF z n et = n := by
  constructor
  · refine (ev_hasSum z n ze).unique ?_
    have h := hasSum_single (f := fun q : ℕ × ℕ => cf ze.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (1, 0) fun q hq => by
      show cf zeR q.1 q.2 • _ = 0
      rw [zeR, cf_mkF, if_neg, zero_smul]; rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2)
    have e : cf ze.1 1 0 • (z ^ 1 * n ^ 0) = z := by
      show cf zeR 1 0 • _ = _; rw [zeR, cf_mkF, if_pos ⟨rfl, rfl⟩]; simp
    simp only [e] at h; exact h
  · refine (ev_hasSum z n et).unique ?_
    have h := hasSum_single (f := fun q : ℕ × ℕ => cf et.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (0, 1) fun q hq => by
      show cf etR q.1 q.2 • _ = 0
      rw [etR, cf_mkF, if_neg, zero_smul]; rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2)
    have e : cf et.1 0 1 • (z ^ 0 * n ^ 1) = n := by
      show cf etR 0 1 • _ = _; rw [etR, cf_mkF, if_pos ⟨rfl, rfl⟩]; simp
    simp only [e] at h; exact h
theorem evN_K0 (φ : Fld →ₐ[ℝ] B) {N : ℕ} (hN : 0 < N) (m : B) (hm : m ^ N = 0) (F : Fld) : evN φ N m hm (K0 F) = φ F := by
  rw [evN_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, PowerSeries.coeff_C, if_pos rfl]
  · intro k _ hk; rw [PowerSeries.coeff_C, if_neg hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hN) h

end evs

/-! ## The algebra of the fold -/

section alg

variable {B : Type} [CommRing B]
/-- `P = ς(1+g)`, `τ = ς⁻²(1+v)²`: from the two conditions to the two equations. -/

theorem fold_alg {σ i g v r Z H τ L X Xb Xv Xbb Xvb d1 d2 j : B} (hσ : σ * i = 1) (hg : (1 + g) * (1 + v) = 1) (hZ : Z = i * (1 + v))
    (hH : H = r * σ * (1 + g)) (hτ : τ = i * i * (1 + v) ^ 2) (hj : (r - τ) * j = 1) (h1 : Xv = Xb + d1) (h2 : Xvb = Xbb + d2)
    (A1 : (Z - H) ^ 2 * X = L * (σ * σ)) (A2 : 2 * (Z - H) * H * X - (Z - H) ^ 2 * Xb = 0) :
    (r - τ) ^ 2 * X = L * (1 + v) ^ 2 ∧ 2 * r * X + (r - τ) * Xb = 0 ∧
    i * i * -(2 * (Z - H) * Z * X + (Z - H) ^ 2 * Xv) = 2 * L + (4 * (1 + g) ^ 2 * (r - τ) * τ * X - (1 + g) ^ 2 * (r - τ) ^ 2 * d1) ∧
    i * i * (2 * (-(H * H) + (Z - H) * H) * X + 4 * (Z - H) * H * Xb - (Z - H) ^ 2 * Xbb) =
      2 * (i * i) * r * X + 4 * (1 + g) ^ 2 * r ^ 2 * X - (1 + g) ^ 2 * (r - τ) ^ 2 * Xbb ∧
    i * i * ((2 * Z * H * X + 2 * (Z - H) * H * Xv - 2 * (Z - H) * Z * Xb - (Z - H) ^ 2 * Xvb) -
      (2 * (-(H * H) + (Z - H) * H) * X + 4 * (Z - H) * H * Xb - (Z - H) ^ 2 * Xbb)) =
      -(4 * (i * i) * r * X) - 2 * (1 + g) ^ 2 * (r - τ) * r * d1 - (1 + g) ^ 2 * (r - τ) ^ 2 * d2 := by
  have e1 : Z = σ * (1 + g) * τ := by
    rw [hZ, hτ]; linear_combination (-(i * (1 + v))) * hσ - (σ * i * i * (1 + v)) * hg
  have e2 : H = σ * (1 + g) * r := by rw [hH]; ring
  have hi : i * i * (σ * σ) = 1 := by linear_combination (σ * i + 1) * hσ
  have hq : (1 + v) ^ 2 * (1 + g) ^ 2 = 1 := by linear_combination ((1 + g) * (1 + v) + 1) * hg
  have B1 : (r - τ) ^ 2 * X = L * (1 + v) ^ 2 := by
    rw [e1, e2] at A1
    linear_combination (i * i * (1 + v) ^ 2) * A1 - ((r - τ) ^ 2 * X * (1 + v) ^ 2 * (1 + g) ^ 2 - L * (1 + v) ^ 2) * hi - ((r - τ) ^ 2 * X) * hq
  have B2 : 2 * r * X + (r - τ) * Xb = 0 := by
    rw [e1, e2] at A2
    have h : (r - τ) * (2 * r * X + (r - τ) * Xb) = 0 := by
      linear_combination (-(i * i * (1 + v) ^ 2)) * A2 - ((r - τ) * (2 * r * X + (r - τ) * Xb) * (1 + v) ^ 2 * (1 + g) ^ 2) * hi
        - ((r - τ) * (2 * r * X + (r - τ) * Xb)) * hq
    linear_combination j * h - (2 * r * X + (r - τ) * Xb) * hj
  have B1' : (1 + g) ^ 2 * (r - τ) ^ 2 * X = L := by linear_combination (1 + g) ^ 2 * B1 + L * hq
  have hzh : Z * H = r := by rw [hZ, hH]; linear_combination (r * (1 + g) * (1 + v)) * hσ + r * hg
  refine ⟨B1, B2, ?_, ?_, ?_⟩
  · rw [e1, e2, h1]
    linear_combination ((1 + g) ^ 2 * (r - τ) * (2 * τ * X - (r - τ) * (Xb + d1))) * hi + (-((1 + g) ^ 2 * (r - τ))) * B2 + 2 * B1'
  · have : 2 * (-(H * H) + (Z - H) * H) * X + 4 * (Z - H) * H * Xb - (Z - H) ^ 2 * Xbb = 2 * r * X + σ * σ * (4 * (1 + g) ^ 2 * r ^ 2 * X - (1 + g) ^ 2 * (r - τ) ^ 2 * Xbb) := by
      have : 4 * (Z - H) * H * Xb = 8 * H * H * X := by rw [e1, e2]; linear_combination (-(4 * σ ^ 2 * (1 + g) ^ 2 * r)) * B2
      rw [this, show 2 * (-(H * H) + (Z - H) * H) * X = 2 * (Z * H) * X - 4 * (H * H) * X by ring, hzh, e1, e2]; ring
    rw [this]; linear_combination (4 * (1 + g) ^ 2 * r ^ 2 * X - (1 + g) ^ 2 * (r - τ) ^ 2 * Xbb) * hi
  · have k1 : (Z - H) * Xb = 2 * H * X := by rw [e1, e2]; linear_combination (-(σ * (1 + g))) * B2
    have : (2 * Z * H * X + 2 * (Z - H) * H * Xv - 2 * (Z - H) * Z * Xb - (Z - H) ^ 2 * Xvb) -
      (2 * (-(H * H) + (Z - H) * H) * X + 4 * (Z - H) * H * Xb - (Z - H) ^ 2 * Xbb) = -(4 * r * X) + σ * σ * (- 2 * (1 + g) ^ 2 * (r - τ) * r * d1 - (1 + g) ^ 2 * (r - τ) ^ 2 * d2) := by
      have e3 : (Z - H) * H = -(σ * σ * (1 + g) ^ 2 * (r - τ) * r) := by rw [e1, e2]; ring
      have e4 : (Z - H) ^ 2 = σ * σ * (1 + g) ^ 2 * (r - τ) ^ 2 := by rw [e1, e2]; ring
      rw [h1, h2]
      linear_combination (-(2 * (Z + H))) * k1 + 2 * d1 * e3 - d2 * e4 - 4 * X * hzh
    rw [this]; linear_combination (- 2 * (1 + g) ^ 2 * (r - τ) * r * d1 - (1 + g) ^ 2 * (r - τ) ^ 2 * d2) * hi

end alg

/-! ## Estimates -/

section est

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

theorem inv_near {a : B} {c : ℝ} (hc : c ≠ 0) (h : ‖a - algebraMap ℝ B c‖ ≤ |c| / 2) : ∃ b, a * b = 1 ∧ ‖b‖ ≤ 2 / |c| := by
  have hc' : 0 < |c| := abs_pos.2 hc
  set t : B := 1 - c⁻¹ • a with ht
  have ht' : t = -(c⁻¹ • (a - algebraMap ℝ B c)) := by
    rw [ht, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]; ring
  have n1 : ‖t‖ ≤ 1 / 2 := by
    rw [ht', norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
    calc _ ≤ |c|⁻¹ * (|c| / 2) := by gcongr
      _ = _ := by field_simp
  have n2 : ‖t‖ < 1 := by linarith
  refine ⟨c⁻¹ • ∑' n, t ^ n, ?_, ?_⟩
  · have h1 := mul_neg_geom_series t n2
    rw [ht, sub_sub_cancel] at h1
    rw [mul_smul_comm, ← smul_mul_assoc]; exact h1
  · have h1 := tsum_geometric_le_of_norm_lt_one t n2
    rw [norm_one, sub_self, zero_add] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have h2 : (1 - ‖t‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc _ ≤ |c|⁻¹ * 2 := by gcongr; exact h1.trans h2
      _ = _ := by field_simp

end est

/-- **Estimates of the fold**, uniform in the algebra. -/
theorem fold_est (fx : Fx) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (B : Type) [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]
    (m : ℝ), 0 ≤ m → m ≤ δ → ∀ e w v g f0 f2 d1 d2 : B, ‖e‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖g‖ ≤ m → ‖f0‖ ≤ m → ‖f2‖ ≤ m →
    let r := algebraMap ℝ B fx.ρs + w
    let τ := e * (1 + v) ^ 2
    let X := sr (c0 fx) r + f0
    let Xbb := sr (c2 fx) r + f2
    (∃ j, (r - τ) * j = 1) ∧ (∃ ri, r * ri = 1 ∧ ‖ri‖ ≤ K) ∧ ‖r‖ ≤ K ∧ ‖r - τ‖ ≤ K ∧
    ‖4 * (1 + g) ^ 2 * (r - τ) * τ * X - (1 + g) ^ 2 * (r - τ) ^ 2 * d1‖ ≤ K * (‖e‖ + ‖d1‖) ∧
    ‖-(4 * e * r * X) - 2 * (1 + g) ^ 2 * (r - τ) * r * d1 - (1 + g) ^ 2 * (r - τ) ^ 2 * d2‖ ≤ K * (‖e‖ + ‖d1‖ + ‖d2‖) ∧
    ‖(2 * e * r * X + 4 * (1 + g) ^ 2 * r ^ 2 * X - (1 + g) ^ 2 * (r - τ) ^ 2 * Xbb) - algebraMap ℝ B (-(fx.ρs ^ 2 * kk0 fx))‖ ≤ K * m := by
  obtain ⟨_, _, hk, _, _, _, _⟩ := facts fx
  have h0 := fx.hs.1
  have h1 := fx.hs.2.le
  set Kx : ℝ := 2 * (|dr (c0 fx) fx.ρs| + (∑' a, |c0 fx a| * 4 ^ a) + |sr (c0 fx) fx.ρs|) + 1 with hKx
  have Kx0 : 0 ≤ Kx := by
    have : 0 ≤ ∑' a, |c0 fx a| * 4 ^ a := tsum_nonneg fun a => by positivity
    positivity
  suffices H : ∃ K3 : ℝ, ∀ (B : Type) [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]
    (m : ℝ), 0 ≤ m → m ≤ 1 → ∀ e w v g f0 f2 : B, ‖e‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖g‖ ≤ m → ‖f0‖ ≤ m → ‖f2‖ ≤ m →
    ∃ x, x = -(fx.ρs ^ 2 * kk0 fx) ∧ Nr (algebraMap ℝ B 2 * e * (algebraMap ℝ B fx.ρs + w) * (sr (c0 fx) (algebraMap ℝ B fx.ρs + w) + f0)
        + algebraMap ℝ B 4 * ((1 + g) * (1 + g)) * ((algebraMap ℝ B fx.ρs + w) * (algebraMap ℝ B fx.ρs + w)) * (sr (c0 fx) (algebraMap ℝ B fx.ρs + w) + f0)
        - ((1 + g) * (1 + g)) * (((algebraMap ℝ B fx.ρs + w) - e * ((1 + v) * (1 + v))) * ((algebraMap ℝ B fx.ρs + w) - e * ((1 + v) * (1 + v)))) *
          (sr (c2 fx) (algebraMap ℝ B fx.ρs + w) + f2)) x K3 m by
    obtain ⟨K3, H⟩ := H
    refine ⟨|K3| + 2 / fx.ρs + 6 + (4 * 4 * 6 * 4 * Kx + 4 * 36) + (4 * 2 * Kx + 2 * 4 * 6 * 2 + 4 * 36), fx.ρs / 10, by positivity, by positivity, by linarith,
      fun B _ _ _ _ m m0 hm e w v g f0 f2 d1 d2 he hw hv hg h0' h2' => ?_⟩
    intro r τ X Xbb
    have m1 : m ≤ 1 / 10 := by linarith
    have nρ : ‖algebraMap ℝ B fx.ρs‖ ≤ 1 := by rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos h0]; exact h1
    have mu : ∀ {a b : B} {x y : ℝ}, ‖a‖ ≤ x → ‖b‖ ≤ y → ‖a * b‖ ≤ x * y := fun ha hb =>
      (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    have ng : ‖1 + g‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have nv : ‖1 + v‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have ng2 : ‖(1 + g) ^ 2‖ ≤ 4 := by rw [pow_two]; exact (mu ng ng).trans (by norm_num)
    have nv2 : ‖(1 + v) ^ 2‖ ≤ 4 := by rw [pow_two]; exact (mu nv nv).trans (by norm_num)
    have nτ : ‖τ‖ ≤ ‖e‖ * 4 := mu le_rfl nv2
    have nr : ‖r‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have nrτ : ‖r - τ‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith)
    have nrτ2 : ‖(r - τ) ^ 2‖ ≤ 36 := by rw [pow_two]; exact (mu nrτ nrτ).trans (by norm_num)
    have nX : ‖X‖ ≤ Kx := (norm_add_le _ _).trans (add_le_add ((Nr.ser (c0_ent fx) h0.le h1 (by linarith) hw).bd (by linarith)) (by linarith))
    have n4 : ‖(4:B)‖ ≤ 4 := by rw [← map_ofNat (algebraMap ℝ B) 4, norm_algebraMap']; norm_num
    have n2 : ‖(2:B)‖ ≤ 2 := by rw [← map_ofNat (algebraMap ℝ B) 2, norm_algebraMap']; norm_num
    have e0 := norm_nonneg e
    have d10 := norm_nonneg d1
    have d20 := norm_nonneg d2
    have p1 : 0 ≤ 2 / fx.ρs := by positivity
    have p2 := abs_nonneg K3
    have ia : |fx.ρs| = fx.ρs := abs_of_pos h0
    refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
    · obtain ⟨j, hj, _⟩ := inv_near (a := r - τ) h0.ne' (by
        rw [show r - τ - algebraMap ℝ B fx.ρs = w - τ by simp only [r]; ring, ia]
        exact (norm_sub_le _ _).trans (by linarith))
      exact ⟨j, hj⟩
    · obtain ⟨j, hj, hj'⟩ := inv_near (a := r) h0.ne' (by
        rw [show r - algebraMap ℝ B fx.ρs = w by simp only [r]; ring, ia]; linarith)
      rw [ia] at hj'
      exact ⟨j, hj, hj'.trans (by linarith)⟩
    · have b1 := mu (mu (mu (mu n4 ng2) nrτ) nτ) nX
      have b2 := mu (mu ng2 nrτ2) (le_refl ‖d1‖)
      refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
      have := mul_nonneg Kx0 e0
      have := mul_nonneg Kx0 d10
      have := mul_nonneg p1 e0
      have := mul_nonneg p1 d10
      have := mul_nonneg p2 e0
      have := mul_nonneg p2 d10
      linarith
    · have b1 := mu (mu (mu n4 (le_refl ‖e‖)) nr) nX
      have b2 := mu (mu (mu (mu n2 ng2) nrτ) nr) (le_refl ‖d1‖)
      have b3 := mu (mu ng2 nrτ2) (le_refl ‖d2‖)
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le b1) b2)) b3).trans ?_)
      have := mul_nonneg Kx0 e0
      have := mul_nonneg Kx0 d10
      have := mul_nonneg Kx0 d20
      have := mul_nonneg p1 e0
      have := mul_nonneg p1 d10
      have := mul_nonneg p1 d20
      have := mul_nonneg p2 e0
      have := mul_nonneg p2 d10
      have := mul_nonneg p2 d20
      linarith
    · obtain ⟨x, hx, hn, _⟩ := H B m m0 (by linarith) e w v g f0 f2 he hw hv hg h0' h2'
      rw [hx] at hn
      have e1 : 2 * e * r * X + 4 * (1 + g) ^ 2 * r ^ 2 * X - (1 + g) ^ 2 * (r - τ) ^ 2 * Xbb = algebraMap ℝ B 2 * e * r * X
          + algebraMap ℝ B 4 * ((1 + g) * (1 + g)) * (r * r) * X - ((1 + g) * (1 + g)) * ((r - e * ((1 + v) * (1 + v))) * (r - e * ((1 + v) * (1 + v)))) * Xbb := by
        rw [map_ofNat, map_ofNat]; simp only [τ]; ring
      rw [e1]
      refine hn.trans (mul_le_mul_of_nonneg_right ?_ m0)
      have := le_abs_self K3
      linarith
  refine ⟨(3 * (3 * (3 * |2| * 1) * (|fx.ρs| + 1)) *
          (|dr (c0 fx) fx.ρs| + (∑' (a : ℕ), |c0 fx a| * 4 ^ a) + |sr (c0 fx) fx.ρs| + 1) +
        3 * (3 * (3 * |4| * (3 * (1 + 1) * (1 + 1))) * (3 * (|fx.ρs| + 1) * (|fx.ρs| + 1))) *
          (|dr (c0 fx) fx.ρs| + (∑' (a : ℕ), |c0 fx a| * 4 ^ a) + |sr (c0 fx) fx.ρs| + 1) +
      3 *
          (3 * (3 * (1 + 1) * (1 + 1)) *
            (3 * (|fx.ρs| + 1 + 3 * 1 * (3 * (1 + 1) * (1 + 1))) * (|fx.ρs| + 1 + 3 * 1 * (3 * (1 + 1) * (1 + 1))))) *
        (|dr (c2 fx) fx.ρs| + (∑' (a : ℕ), |c2 fx a| * 4 ^ a) + |sr (c2 fx) fx.ρs| + 1) : ℝ),
    fun B _ _ _ _ m m0 m1 e w v g f0 f2 he hw hv hg h0' h2' => ?_⟩
  · have sm : ∀ {y : B}, ‖y‖ ≤ m → Nr y 0 1 m := fun hy => Nr.small zero_le_one (by rwa [one_mul])
    have hr := (Nr.cst (B := B) fx.ρs m0).add (sm hw)
    have hX := (Nr.ser (B := B) (c0_ent fx) h0.le h1 m1 hw).add (sm h0')
    have hXb := (Nr.ser (B := B) (c2_ent fx) h0.le h1 m1 hw).add (sm h2')
    have hg1 := (Nr.one (B := B) m0).add (sm hg)
    have hv1 := (Nr.one (B := B) m0).add (sm hv)
    have hrt := hr.sub ((sm he).mul (hv1.mul hv1 m0 m1) m0 m1)
    have F := ((((((Nr.cst (B := B) 2 m0).mul (sm he) m0 m1).mul hr m0 m1).mul hX m0 m1).add
      ((((Nr.cst (B := B) 4 m0).mul (hg1.mul hg1 m0 m1) m0 m1).mul (hr.mul hr m0 m1) m0 m1).mul hX m0 m1)).sub
      (((hg1.mul hg1 m0 m1).mul (hrt.mul hrt m0 m1) m0 m1).mul hXb m0 m1))
    refine ⟨_, ?_, F⟩
    rw [hk]; unfold x0; ring

end FoldT

end

end ExA

end KerrPerfectFluid
