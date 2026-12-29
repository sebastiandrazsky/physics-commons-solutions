import Ring.Main
import Ring.Xform
import Ring.Decomp
import Ring.Pos
/-! # Positivity of the conformal factor on the whole exterior, for all parameters of the black ring domain -/
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Ring5
/-- The parameter domain of the black rings. With `z = √w` it reads `z > 2`, `|m| ≤ 1/(1+z)`, `|b| < 1`, `|c| < 1` and
`F± = 1 - q²(w-4)((1-m)²-m²w) ± q(1-m)(w-4) > 0`. -/
structure RingPar (P : Par) : Prop where
  hw : 4 < P.w
  hm : |P.m| < 1
  hmw : P.m ^ 2 * P.w ≤ (1 - |P.m|) ^ 2
  hb : |P.b| < 1
  hc : |P.c| < 1
  hF1 : 0 < 1 - P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) + P.q * (1 - P.m) * (P.w - 4)
  hF2 : 0 < 1 - P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) - P.q * (1 - P.m) * (P.w - 4)
/-- The exterior region: `u` lies between the two (negative) roots of `q₁`, and `v` between the larger root of `q₁` and the smallest root of
`q₂` (the horizon). -/
structure Ext (P : Par) (u v : ℝ) : Prop where
  hu : u ^ 2 + (P.w - 2) * u + 1 < 0
  hv : 0 < v ^ 2 + (P.w - 2) * v + 1
  hv1 : -1 < v
  hv2 : 0 < P.m ^ 2 * v ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * v + 1
  hv3 : 2 * P.m ^ 2 * v < 1 + P.m ^ 2 - P.m ^ 2 * P.w
section
variable {P : Par} (H : RingPar P) {u v : ℝ} (U : Ext P u v)
include H
theorem aux_T0 : 0 ≤ 1 + P.m ^ 2 - P.m ^ 2 * P.w := by
  have := H.hmw; have h1 := abs_nonneg P.m; have : |P.m| ^ 2 = P.m ^ 2 := sq_abs _
  nlinarith
theorem X_pos (U : Ext P u v) : 0 < P.f XA u v / (P.m - 1) := by
  obtain ⟨hw, hm, hmw, hb, hc, hF1, hF2⟩ := H
  have hm1 : P.m < 1 := (abs_lt.1 hm).2
  have hm2 : -1 < P.m := (abs_lt.1 hm).1
  have hμ : 0 < 1 - P.m := by linarith
  -- z and ρ
  obtain ⟨z, hz0, hz⟩ : ∃ z : ℝ, 0 < z ∧ z ^ 2 = P.w := ⟨√P.w, Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hz2 : 2 < z := lt_of_pow_lt_pow_left₀ 2 hz0.le (by rw [hz]; linarith)
  obtain ⟨sk, hsk0, hsk⟩ : ∃ sk : ℝ, 0 < sk ∧ sk ^ 2 = z ^ 2 - 4 := ⟨√(z ^ 2 - 4), Real.sqrt_pos.2 (by rw [hz]; linarith), Real.sq_sqrt (by rw [hz]; linarith)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (z - sk) / 2 := ⟨_, rfl⟩
  have hskz : sk < z := lt_of_pow_lt_pow_left₀ 2 hz0.le (by rw [hsk]; linarith)
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hzr : z * ρ = 1 + ρ ^ 2 := by rw [hρ]; linear_combination -(1 / 4) * hsk
  have hsr : sk * ρ = 1 - ρ ^ 2 := by rw [hρ]; linear_combination -(1 / 4) * hsk
  have hρ1 : ρ < 1 := by
    have : 0 < sk * ρ := mul_pos hsk0 hρ0
    rw [hsr] at this
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
  have hn0 : ρ ≠ 0 := hρ0.ne'
  -- |m| (1+z) ≤ 1
  have hmz : |P.m| * (1 + z) ≤ 1 := by
    have h1 : (|P.m| * z) ^ 2 ≤ (1 - |P.m|) ^ 2 := by rw [mul_pow, sq_abs, hz]; exact hmw
    have := abs_le_of_sq_le_sq h1 (by linarith)
    have := le_abs_self (|P.m| * z)
    linarith
  have hE0 : P.m ^ 2 * P.w ≤ (1 - P.m) ^ 2 := by
    exact hmw.trans (pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self P.m]) 2)
  have hE1 : P.m ^ 2 * P.w ≤ (1 + P.m) ^ 2 := by
    exact hmw.trans (pow_le_pow_left₀ (by linarith) (by linarith [neg_abs_le P.m]) 2)
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - P.m) ^ 2 - P.m ^ 2 * P.w := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * P.m / (1 - P.m) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.q * (1 - P.m) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 4 * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) / (1 - P.m) ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * (P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w)) := ⟨_, rfl⟩
  have he' : e = 4 - M ^ 2 * z ^ 2 := by rw [he, hM, hz]; field_simp; ring
  have hL' : L = Q ^ 2 * sk ^ 2 * e := by rw [hL, he, hQ, hsk, hz]; field_simp
  have he0 : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith) (by positivity)
  have hM0 : 1 + M = (1 + P.m) / (1 - P.m) := by rw [hM]; field_simp; ring
  have hM1 : 0 < 1 + M := by rw [hM0]; exact div_pos (by linarith) hμ
  have hMz : M ^ 2 * z ^ 2 ≤ 4 := by linarith
  have hMs : M ^ 2 < 1 := by
    by_contra h
    have h := mul_le_mul_of_nonneg_right (not_lt.1 h) (sq_nonneg z)
    rw [one_mul, hz] at h; rw [hz] at hMz; linarith
  have hM2 : M ^ 2 * z ^ 2 ≤ 4 * (1 + M) ^ 2 := by
    rw [hM0, hM, hz, div_pow, div_pow, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hM3 : M * z ≤ 2 := by
    have : (M * z) ^ 2 ≤ 2 ^ 2 := by rw [mul_pow]; linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (by norm_num))
  have hYn1 : 0 < 4 - L + 4 * Q * sk ^ 2 := by rw [hL, hQ, hsk, hz]; linarith
  have hYn2 : 0 < 4 - L - 4 * Q * sk ^ 2 := by rw [hL, hQ, hsk, hz]; linarith
  have hL0 : 0 ≤ L := by rw [hL']; positivity
  have hb1 : P.b ^ 2 < 1 := by have := sq_lt_sq' (abs_lt.1 hb).1 (abs_lt.1 hb).2; linarith
  have hc1 : P.c ^ 2 < 1 := by have := sq_lt_sq' (abs_lt.1 hc).1 (abs_lt.1 hc).2; linarith
  have hYn : (4 * Q * sk ^ 2) ^ 2 < (4 - L) ^ 2 := by have := mul_pos hYn1 hYn2; linarith
  have hD5 : 0 < sk * (4 + L) := mul_pos hsk0 (by linarith)
  let D : Dt5 := Dt5.mk z (sk ^ 2) e M (z * (4 * M * (1 + M) + e) / (4 * (1 + M))) (4 - L) (4 * Q * sk ^ 2) (sk * (4 + L)) (1 + P.b ^ 2) (2 * P.b) (1 + P.c ^ 2) (2 * P.c)
    (1 - P.b ^ 2) (1 - P.c ^ 2) hz2 hsk he' he0 hM1 hMs hM2 hM3 (by field_simp) (by linarith) hYn hD5 (by rw [hL']; ring)
    (by linarith) (by linarith) (by positivity) (by ring) (by positivity) (by ring)
  -- the coordinates
  obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, r2 = 1 / ρ ^ 2 := ⟨_, rfl⟩
  have hr2' : r2 * ρ ^ 2 = 1 := by rw [hr2]; field_simp
  have hρ2 : ρ ^ 2 < 1 := by have := pow_lt_pow_left₀ hρ1 hρ0.le two_ne_zero; linarith
  have hr21 : 1 < r2 := by rw [hr2, lt_div_iff₀ (by positivity)]; linarith
  have hsum : ρ ^ 2 + r2 = P.w - 2 := by
    have : (ρ ^ 2 + r2 - (P.w - 2)) * ρ ^ 2 = 0 := by rw [← hz]; linear_combination hr2' - (z * ρ + 1 + ρ ^ 2) * hzr
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  have q1f : ∀ x : ℝ, x ^ 2 + (P.w - 2) * x + 1 = (x + ρ ^ 2) * (x + r2) := fun x => by rw [← hsum]; linear_combination -hr2'
  have hu := U.hu; have hv := U.hv
  rw [q1f] at hu hv
  have hu1 : 0 < u + r2 := by
    by_contra h
    exact absurd (mul_nonneg_of_nonpos_of_nonpos (by linarith : u + ρ ^ 2 ≤ 0) (not_lt.1 h)) (not_le.2 hu)
  have hu2 : u + ρ ^ 2 < 0 := by
    by_contra h
    exact absurd (mul_nonneg (not_lt.1 h) hu1.le) (not_le.2 hu)
  have hv0 : 0 < v + r2 := by linarith [U.hv1]
  have hτ : 0 < v + ρ ^ 2 := (mul_pos_iff_of_pos_right hv0).1 hv
  have ha : 0 < ρ * (v + r2) := mul_pos hρ0 hv0
  -- v ≤ z + 1
  have hvz : v ≤ z + 1 := by
    by_contra hcon
    have hcon := lt_of_not_ge hcon
    have h1 : P.m ^ 2 * (1 + z) ^ 2 ≤ 1 := by
      have : (|P.m| * (1 + z)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmz 2
      rw [mul_pow, sq_abs] at this; linarith
    have h2 : P.m ^ 2 * (z + 1) ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * (z + 1) + 1 ≤ 0 := by
      have : P.m ^ 2 * (z + 1) ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * (z + 1) + 1 = z * (P.m ^ 2 * (1 + z) ^ 2 - 1) := by rw [← hz]; ring
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hz0.le (by linarith)
    have h3 := U.hv2; have h4 := U.hv3
    have h5 : P.m ^ 2 * (v + (z + 1)) ≤ 2 * P.m ^ 2 * v := by have := mul_nonneg (sq_nonneg P.m) (sub_nonneg.2 hcon.le); linarith
    have h6 : (v - (z + 1)) * (P.m ^ 2 * (v + (z + 1)) - (1 + P.m ^ 2 - P.m ^ 2 * P.w)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hτa : v + ρ ^ 2 ≤ ρ * (v + r2) := by
    have h1 : (z + 1) * (1 - ρ) = ρ * r2 - ρ ^ 2 := by
      have : ((z + 1) * (1 - ρ) - (ρ * r2 - ρ ^ 2)) * ρ = 0 := by linear_combination (1 - ρ) * hzr - hr2'
      have := (mul_eq_zero.1 this).resolve_right hn0
      linarith
    have := mul_le_mul_of_nonneg_right hvz (by linarith : (0 : ℝ) ≤ 1 - ρ)
    linarith
  have hm3 : 0 < 1 - P.m ^ 2 := by have := mul_pos hμ (by linarith : 0 < 1 + P.m); linarith
  have hJe : D.J = z * (1 - P.m ^ 2 * (z ^ 2 - 3)) / (1 - P.m ^ 2) := by
    show z * (4 * M * (1 + M) + e) / (4 * (1 + M)) = _
    have a1 : (1 : ℝ) + P.m ≠ 0 := by linarith
    have a2 : (1 : ℝ) - P.m ^ 2 ≠ 0 := hm3.ne'
    rw [hM0, hM, he, ← hz]; field_simp; ring
  have hm3 : 0 < 1 - P.m ^ 2 := hm3
  have hJ2 : 2 ≤ D.J := by
    rw [hJe, le_div_iff₀ hm3]
    have h1 : P.m ^ 2 * (1 + z) ^ 2 ≤ 1 := by
      have : (|P.m| * (1 + z)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmz 2
      rw [mul_pow, sq_abs] at this; linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ z - 2)
    linarith
  have hquad : 0 ≤ (v + ρ ^ 2) ^ 2 - D.J * (ρ * (v + r2) * (v + ρ ^ 2)) + (ρ * (v + r2)) ^ 2 := by
    have hT0 := aux_T0 ⟨hw, hm, hmw, hb, hc, hF1, hF2⟩
    have hq : 0 < P.m ^ 2 * ρ ^ 4 + (1 + P.m ^ 2 - P.m ^ 2 * P.w) * ρ ^ 2 + 1 := by positivity
    have key : (P.m ^ 2 * ρ ^ 4 + (1 + P.m ^ 2 - P.m ^ 2 * P.w) * ρ ^ 2 + 1) * ((v + ρ ^ 2) ^ 2 - D.J * (ρ * (v + r2) * (v + ρ ^ 2)) + (ρ * (v + r2)) ^ 2)
        = (P.m ^ 2 * v ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * v + 1) * ((1 - ρ ^ 4) ^ 2 / ρ ^ 2) := by
      have hzz : z = (1 + ρ ^ 2) / ρ := by rw [eq_div_iff hn0]; exact hzr
      rw [hJe, hr2, ← hz, hzz]; field_simp; ring
    have : 0 ≤ (P.m ^ 2 * v ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * v + 1) * ((1 - ρ ^ 4) ^ 2 / ρ ^ 2) := mul_nonneg U.hv2.le (by positivity)
    rw [← key] at this
    exact nonneg_of_mul_nonneg_right this hq
  have p0 : 0 ≤ D.q0 (ρ * (v + r2)) (v + ρ ^ 2) := Dt5.q0_nonneg ha hτ.le (by have := mul_le_mul_of_nonneg_right hJ2 ha.le; linarith) hquad
  have p2 : 0 ≤ D.q2 (ρ * (v + r2)) (v + ρ ^ 2) := by
    refine Dt5.q2_nonneg ha hτ.le ?_ hquad
    refine le_of_mul_le_mul_left ?_ ha
    have := pow_le_pow_left₀ hτ.le hτa 2
    linarith
  have p1 : 0 < D.q1 (ρ * (v + r2)) (v + ρ ^ 2) := Dt5.q1_pos ha hτ.le hτa
  -- the decomposition
  have hdec := dec (1 - u) (1 - v) ρ M Q P.c P.b z sk e L (1 + r2) hn0 hzr hsr (by linear_combination hr2') (by rw [he']; linear_combination -(M ^ 2) * (z * ρ + 1 + ρ ^ 2) * hzr)
    (by
      have h1 : e * ρ ^ 2 = 4 * ρ ^ 2 - M ^ 2 * (1 + ρ ^ 2) ^ 2 := by rw [he']; linear_combination -(M ^ 2) * (z * ρ + 1 + ρ ^ 2) * hzr
      rw [← h1, ← hsr, hL']; ring)
  have e0 : qq0 (1 - v) ρ M Q P.c P.b z sk e L (1 + r2) = D.q0 (ρ * (v + r2)) (v + ρ ^ 2) := by
    simp only [qq0, Dt5.q0, Dt5.m0, Dt5.m1, D]; ring
  have e1 : qq1 (1 - v) ρ M Q P.c P.b z sk e L (1 + r2) = D.q1 (ρ * (v + r2)) (v + ρ ^ 2) := by
    simp only [qq1, Dt5.q1, Dt5.m0, Dt5.m1, D]; ring
  have e2 : qq2 (1 - v) ρ M Q P.c P.b z sk e L (1 + r2) = D.q2 (ρ * (v + r2)) (v + ρ ^ 2) := by
    simp only [qq2, Dt5.q2, Dt5.m0, Dt5.m1, D]; ring
  rw [e0, e1, e2] at hdec
  have hp : 0 < 4 * ((sk * sk) * (sk * sk)) * (ρ * ρ) * p16 (1 - u) (1 - v) M Q P.c P.b z e L := by
    rw [hdec]
    have f1 : 0 < 1 + r2 - (1 - u) := by linarith
    have f2 : 0 < 1 - u - (1 + ρ * ρ) := by linarith
    have := mul_pos (mul_pos hρ0 (mul_pos f1 f2)) p1
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ ρ * ρ * ((1 + r2 - (1 - u)) * (1 + r2 - (1 - u)))) p0
    have := mul_nonneg (mul_self_nonneg (1 - u - (1 + ρ * ρ))) p2
    linarith
  have hp16 : 0 < p16 (1 - u) (1 - v) M Q P.c P.b z e L := (mul_pos_iff_of_pos_left (by positivity)).1 hp
  have hx : P.f XA u v / (P.m - 1) = p16 (1 - u) (1 - v) (2 * P.m / (1 - P.m)) (P.q * (1 - P.m)) P.c P.b z
      (4 * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w) / (1 - P.m) ^ 2) (4 * (P.q ^ 2 * (P.w - 4) * ((1 - P.m) ^ 2 - P.m ^ 2 * P.w))) / 16 := Xf_eq (P.pt u v) hμ.ne' z hz
  rw [hx, ← hM, ← hQ, ← he, ← hL]
  linarith
/-- On the exterior the conformal factor is positive and `g(u) < 0 < g(v)`. -/
theorem ext_dom (U : Ext P u v) : 0 < P.chi u v ∧ P.g u < 0 ∧ 0 < P.g v := by
  have hX := X_pos H U
  have hT0 := aux_T0 H
  have hw := H.hw
  have hu0 : u < 0 := by
    by_contra h
    have := U.hu; have h := not_lt.1 h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P.w - 2) h, sq_nonneg u]
  have huv : u < v := by
    by_contra h
    have h := not_lt.1 h
    have h1 := U.hu; have h2 := U.hv; have h3 := U.hv1
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ u + v + (P.w - 2))]
  refine ⟨?_, ?_, ?_⟩
  · have e : P.chi u v = P.f XA u v / (P.m - 1) / (P.w ^ 2 * (u - v) ^ 2) := by
      rw [Par.chi, div_div, mul_assoc]
    rw [e]
    have : u - v ≠ 0 := by linarith
    have : P.w ≠ 0 := by linarith
    exact div_pos hX (by positivity)
  · have : 0 < P.m ^ 2 * u ^ 2 - (1 + P.m ^ 2 - P.m ^ 2 * P.w) * u + 1 := by nlinarith [mul_nonneg hT0 (neg_nonneg.2 hu0.le), sq_nonneg (P.m * u)]
    exact mul_neg_of_neg_of_pos U.hu this
  · exact mul_pos U.hv U.hv2
end
/-- **Field equations on the exterior of the black rings.** For every value of the five parameters in the black ring domain and every point of the exterior
region the metric and the gauge field satisfy the field equations of five-dimensional minimal supergravity; the conformal factor is positive there and
`g(u) < 0 < g(v)`. -/
theorem black_ring (P : Par) (H : RingPar P) (x : Fin 5 → ℝ) (U : Ext P (x 3) (x 4)) :
    Einstein P.metric P.gauge x ∧ Maxwell P.metric P.gauge x ∧ 0 < P.chi (x 3) (x 4) ∧ P.g (x 3) < 0 ∧ 0 < P.g (x 4) := by
  obtain ⟨h1, h2, h3⟩ := ext_dom H U
  obtain ⟨e, m⟩ := P.field_equations x h1 h2.ne h3.ne'
  exact ⟨e, m, h1, h2, h3⟩
end Ring5
