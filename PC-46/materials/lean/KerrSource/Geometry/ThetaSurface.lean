import KerrSource.Geometry.Quotients

/-! Algebra on the surface: exterior equations and the jump formula. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

/-! ### First jets at a point -/

/-- `f` has the first derivatives `a = ∂_y f`, `b = ∂_z f` at `p`. -/
private def ThetaS_J (f : Pt → ℝ) (p : Pt) (a b : ℝ) : Prop :=
  HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p

namespace ThetaS_J

variable {f g : Pt → ℝ} {p : Pt} {a b a' b' : ℝ}

private theorem dy_eq (h : ThetaS_J f p a b) : dy f p = a := by
  rw [dy, HasFDerivAt.fderiv h]; simp

private theorem dz_eq (h : ThetaS_J f p a b) : dz f p = b := by
  rw [dz, HasFDerivAt.fderiv h]; simp

private theorem diff (h : ThetaS_J f p a b) : DifferentiableAt ℝ f p := HasFDerivAt.differentiableAt h

private theorem of_diff (h : DifferentiableAt ℝ f p) : ThetaS_J f p (dy f p) (dz f p) := by
  have e : fderiv ℝ f p = dy f p • ContinuousLinearMap.fst ℝ ℝ ℝ + dz f p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.1 • ((1, 0) : Pt) + v.2 • ((0, 1) : Pt) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [dy, dz, mul_comm]
  unfold ThetaS_J
  rw [← e]; exact h.hasFDerivAt

private theorem congr (h : ThetaS_J f p a b) (ha : a = a') (hb : b = b') : ThetaS_J f p a' b' := by
  subst ha hb; exact h

private theorem cst (c : ℝ) : ThetaS_J (fun _ => c) p 0 0 := by
  have := hasFDerivAt_const (𝕜 := ℝ) c p
  unfold ThetaS_J; simpa using this

private theorem fst' : ThetaS_J (fun q : Pt => q.1) p 1 0 := by
  have := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  unfold ThetaS_J; simpa using this

private theorem add (h : ThetaS_J f p a b) (k : ThetaS_J g p a' b') :
    ThetaS_J (fun q => f q + g q) p (a + a') (b + b') := by
  refine (HasFDerivAt.add h k).congr_fderiv ?_
  ext <;> simp

private theorem sub (h : ThetaS_J f p a b) (k : ThetaS_J g p a' b') :
    ThetaS_J (fun q => f q - g q) p (a - a') (b - b') := by
  refine (HasFDerivAt.sub h k).congr_fderiv ?_
  ext <;> simp

private theorem mul (h : ThetaS_J f p a b) (k : ThetaS_J g p a' b') :
    ThetaS_J (fun q => f q * g q) p (a * g p + f p * a') (b * g p + f p * b') := by
  refine (HasFDerivAt.mul h k).congr_fderiv ?_
  ext <;> simp <;> ring

private theorem pow (h : ThetaS_J f p a b) (n : ℕ) :
    ThetaS_J (fun q => f q ^ n) p (n * f p ^ (n - 1) * a) (n * f p ^ (n - 1) * b) := by
  refine (HasFDerivAt.pow h n).congr_fderiv ?_
  ext <;> simp

private theorem inv (h : ThetaS_J f p a b) (h0 : f p ≠ 0) :
    ThetaS_J (fun q => (f q)⁻¹) p (-a / f p ^ 2) (-b / f p ^ 2) := by
  refine ((hasDerivAt_inv h0).comp_hasFDerivAt p h).congr_fderiv ?_
  ext <;> simp <;> ring

private theorem div (h : ThetaS_J f p a b) (k : ThetaS_J g p a' b') (h0 : g p ≠ 0) :
    ThetaS_J (fun q => f q / g q) p ((a * g p - f p * a') / g p ^ 2) ((b * g p - f p * b') / g p ^ 2) := by
  have := h.mul (k.inv h0)
  simp only [← div_eq_mul_inv] at this
  exact this.congr (by field_simp; ring) (by field_simp; ring)

private theorem sqrt (h : ThetaS_J f p a b) (h0 : f p ≠ 0) :
    ThetaS_J (fun q => Real.sqrt (f q)) p (a / (2 * Real.sqrt (f p))) (b / (2 * Real.sqrt (f p))) := by
  refine (HasFDerivAt.sqrt h h0).congr_fderiv ?_
  ext <;> simp <;> ring

end ThetaS_J

private theorem ThetaS_of_smooth {f : Pt → ℝ} (h : ContDiff ℝ ∞ f) (p : Pt) : ThetaS_J f p (dy f p) (dz f p) :=
  .of_diff (h.differentiable (by simp) p)

/-! ### Tangential derivative along `S` -/

private theorem ThetaS_tang {g : Pt → ℝ} {p : Pt} (hd : DifferentiableAt ℝ g p) (hp : 0 < p.1) (hS : p.1 + p.2 ^ 2 = 1)
    (h0 : ∀ q : Pt, 0 < q.1 → q.1 + q.2 ^ 2 = 1 → g q = 0) : dz g p = 2 * p.2 * dy g p := by
  have hγ : HasDerivAt (fun z : ℝ => ((1 - z ^ 2, z) : Pt)) (-(2 * p.2), 1) p.2 := by
    have := ((hasDerivAt_pow 2 p.2).const_sub 1).prodMk (hasDerivAt_id p.2)
    simpa using this
  have hpe : ((1 - p.2 ^ 2, p.2) : Pt) = p := Prod.ext (by simp; linarith) rfl
  have h1 : HasDerivAt (fun z : ℝ => g (1 - z ^ 2, z)) (fderiv ℝ g p (-(2 * p.2), 1)) p.2 := by
    refine HasFDerivAt.comp_hasDerivAt p.2 ?_ hγ
    rw [hpe]; exact hd.hasFDerivAt
  have h2 : (fun z : ℝ => g (1 - z ^ 2, z)) =ᶠ[nhds p.2] fun _ => 0 := by
    have : ∀ᶠ z in nhds p.2, 0 < 1 - z ^ 2 :=
      (by fun_prop : Continuous fun z : ℝ => 1 - z ^ 2).continuousAt.eventually_const_lt (by linarith)
    filter_upwards [this] with z hz using h0 (1 - z ^ 2, z) hz (by simp)
  have h3 : fderiv ℝ g p (-(2 * p.2), 1) = 0 := h1.unique ((hasDerivAt_const p.2 (0:ℝ)).congr_of_eventuallyEq h2)
  have h4 : fderiv ℝ g p (-(2 * p.2), 1) = -(2 * p.2) * dy g p + dz g p := by
    have : ((-(2 * p.2), 1) : Pt) = (-(2 * p.2)) • ((1, 0) : Pt) + ((0, 1) : Pt) := by ext <;> simp
    rw [this, map_add, map_smul]; rfl
  linarith

/-! ### Algebra for the extremal Kerr solution -/

/-- Logarithmic jets of the Weyl functions of extremal Kerr satisfy the two quadrature equations. Here `y Q² = r² - P²`,
`∂_z(P + iϖQ) = A + iϖ Q b`. -/
private theorem ThetaS_kerr {y Q P r M A b D S Ly Lz Ty Tz Ey Ez : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hD0 : D ≠ 0) (hS0 : S ≠ 0)
    (hy : y = (r ^ 2 - P ^ 2) / Q ^ 2)
    (hD : D = r ^ 4 - M ^ 2 * (r ^ 2 - P ^ 2)) (hS : S = r ^ 2 * (r + M) ^ 2 + M ^ 2 * P ^ 2)
    (hLy : Ly = -M*Q*(2*A*M^3*P^2 + 3*A*M^2*P^2*r - A*M^2*r^3 - 2*A*M*r^4 - A*r^5 - 2*M^3*P^3*b + 2*M^3*P*b*r^2 - 3*M^2*P^3*b*r + 3*M^2*P*b*r^3 + 2*M*P*b*r^4 + P*b*r^5) / (D * S))
    (hLz : Lz = 2*M*(-2*A*M^3*P^3 + 2*A*M^3*P*r^2 - 3*A*M^2*P^3*r + 3*A*M^2*P*r^3 + 2*A*M*P*r^4 + A*P*r^5 + 2*M^3*P^4*b - 2*M^3*P^2*b*r^2 + 3*M^2*P^4*b*r - 4*M^2*P^2*b*r^3 + M^2*b*r^5 - 2*M*P^2*b*r^4 + 2*M*b*r^6 - P^2*b*r^5 + b*r^7) / (D * S))
    (hTy : Ty = -M^2*Q*(-A*M^2*P^4 + 2*A*M^2*P^2*r^2 - A*M^2*r^4 + 4*A*M*P^2*r^3 - 2*A*M*r^5 + 3*A*P^2*r^4 - A*r^6 + M^2*P^5*b - 2*M^2*P^3*b*r^2 + M^2*P*b*r^4 - 4*M*P^3*b*r^3 + 4*M*P*b*r^5 - 3*P^3*b*r^4 + 3*P*b*r^6) / (r * D * S))
    (hTz : Tz = 2*M^2*Q^2*(-A*M^2*P^3 + A*M^2*P*r^2 + 4*A*M*P*r^3 + 3*A*P*r^4 + M^2*P^4*b - 2*M^2*P^2*b*r^2 + M^2*b*r^4 - 4*M*P^2*b*r^3 + 2*M*b*r^5 - 3*P^2*b*r^4 + b*r^6) / (r * D * S))
    (hEy : Ey = -M^2*Q*(2*A*P^2 - A*r^2 - 2*P^3*b + 2*P*b*r^2) / (r ^ 2 * D))
    (hEz : Ez = 2*M^2*(r ^ 2 - P ^ 2)*(2*A*P - 2*P^2*b + b*r^2) / (r ^ 2 * D)) :
    (y * Tz ^ 2 - 4 * Ty ^ 2) / (2 * Q) - Q * (Lz ^ 2 - 4 * y * Ly ^ 2) / 2 + (Ez * (Q * b) - 2 * Ey * A) = 0 ∧
    2 * y * Ty * Tz / Q - 2 * y * Q * Ly * Lz + (A * Ez + 2 * y * (Q * b) * Ey) = 0 := by
  subst hLy hLz hTy hTz hEy hEz hy
  constructor
  · field_simp
    subst hD hS; ring1
  · field_simp
    subst hD hS; ring1

private theorem ThetaS_ext_alg {y Q P r M A B Qzz Pzz Qy Qyy Py ry rz D S Dy Dz Sy Sz Pzy Qzy : ℝ} (hy0 : 0 < y) (hr : 0 < r)
    (hQ : 0 < Q) (hA : 0 < A) (hr2 : r ^ 2 = P ^ 2 + y * Q ^ 2) (hD0 : 0 < D) (hS0 : 0 < S)
    (hry : 2 * r * ry = 2 * P * Py + Q ^ 2 + 2 * y * Q * Qy) (hrz : 2 * r * rz = 2 * P * A + 2 * y * Q * B)
    (eD : D = r ^ 4 - M ^ 2 * y * Q ^ 2) (eS : S = r ^ 2 * (r + M) ^ 2 + M ^ 2 * P ^ 2)
    (eDy : Dy = 4 * r ^ 3 * ry - M ^ 2 * (Q ^ 2 + 2 * y * Q * Qy))
    (eDz : Dz = 4 * r ^ 3 * rz - M ^ 2 * (2 * y * Q * B))
    (eSy : Sy = (2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * ry + 2 * M ^ 2 * P * Py)
    (eSz : Sz = (2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * rz + 2 * M ^ 2 * P * A)
    (c1 : Py = -B / 2) (c2 : Q + 2 * y * Qy = A) (c3 : 2 * Pzy = -Qzz) (c4 : B + 2 * y * Qzy = Pzz)
    (c5 : 6 * Qy + 4 * y * Qyy = -Qzz) :
    (D / S) ^ 2 * (y * (-2 * M ^ 2 * ((rz * Q ^ 2 + (r + M) * (2 * Q * B)) * D - (r + M) * Q ^ 2 * Dz) / D ^ 2) ^ 2
        - 4 * (-2 * M ^ 2 * (r + M) * Q ^ 2 / D
          + y * (-2 * M ^ 2 * ((ry * Q ^ 2 + (r + M) * (2 * Q * Qy)) * D - (r + M) * Q ^ 2 * Dy) / D ^ 2)) ^ 2) / (2 * Q)
      - 2 * Q * (((Dz * S - D * Sz) / S ^ 2) ^ 2 - 4 * y * ((Dy * S - D * Sy) / S ^ 2) ^ 2) / (4 * (D / S) ^ 2)
      + (((Dz * r - 4 * rz * D) / r ^ 5 * (A ^ 2 + y * B ^ 2) + D / r ^ 4 * (2 * A * Pzz + 2 * y * B * Qzz)) * B
        - 2 * ((Dy * r - 4 * ry * D) / r ^ 5 * (A ^ 2 + y * B ^ 2) + D / r ^ 4 * (2 * A * Pzy + B ^ 2 + 2 * y * B * Qzy))
          * (Q + 2 * y * Qy)) / (D / r ^ 4 * (A ^ 2 + y * B ^ 2))
      + (6 * Qy + 4 * y * Qyy - Qzz) = 0 ∧
    2 * y * (D / S) ^ 2 * (-2 * M ^ 2 * (r + M) * Q ^ 2 / D
          + y * (-2 * M ^ 2 * ((ry * Q ^ 2 + (r + M) * (2 * Q * Qy)) * D - (r + M) * Q ^ 2 * Dy) / D ^ 2))
        * (-2 * M ^ 2 * ((rz * Q ^ 2 + (r + M) * (2 * Q * B)) * D - (r + M) * Q ^ 2 * Dz) / D ^ 2) / Q
      - 2 * y * Q * ((Dy * S - D * Sy) / S ^ 2) * ((Dz * S - D * Sz) / S ^ 2) / (D / S) ^ 2
      + ((Q + 2 * y * Qy)
          * ((Dz * r - 4 * rz * D) / r ^ 5 * (A ^ 2 + y * B ^ 2) + D / r ^ 4 * (2 * A * Pzz + 2 * y * B * Qzz))
        + 2 * y * B * ((Dy * r - 4 * ry * D) / r ^ 5 * (A ^ 2 + y * B ^ 2)
          + D / r ^ 4 * (2 * A * Pzy + B ^ 2 + 2 * y * B * Qzy))) / (D / r ^ 4 * (A ^ 2 + y * B ^ 2))
      - 2 * (B + 2 * y * Qzy) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = Q * b := ⟨B / Q, by field_simp⟩
  have hy : y = (r ^ 2 - P ^ 2) / Q ^ 2 := by rw [hr2]; field_simp; ring
  have ery : ry = Q * (A - P * b) / (2 * r) := by
    field_simp; linear_combination hry + 2 * P * c1 + Q * c2
  have erz : rz = (P * A + (r ^ 2 - P ^ 2) * b) / r := by
    field_simp; linear_combination hrz / 2 - b * hr2
  have eX : y * Q ^ 2 = r ^ 2 - P ^ 2 := by linarith
  have eDy' : Dy = -Q * (A * M ^ 2 - 2 * A * r ^ 2 + 2 * P * b * r ^ 2) := by
    rw [eDy, show Q ^ 2 + 2 * y * Q * Qy = Q * A by rw [← c2]; ring, ery]; field_simp; ring
  have eDz' : Dz = 2 * (2 * A * P * r ^ 2 - (M ^ 2 - 2 * r ^ 2) * b * (r ^ 2 - P ^ 2)) := by
    rw [eDz, erz]; field_simp; linear_combination (-2 * M ^ 2 * b) * eX
  have eSy' : Sy = (2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * (Q * (A - P * b) / (2 * r)) - M ^ 2 * P * (Q * b) := by
    rw [eSy, ery, c1]; ring
  rw [erz] at eSz
  have eD' : D = r ^ 4 - M ^ 2 * (r ^ 2 - P ^ 2) := by rw [eD, ← eX]; ring
  obtain ⟨Ly, hLy⟩ : ∃ x, x = -M*Q*(2*A*M^3*P^2 + 3*A*M^2*P^2*r - A*M^2*r^3 - 2*A*M*r^4 - A*r^5 - 2*M^3*P^3*b + 2*M^3*P*b*r^2 - 3*M^2*P^3*b*r + 3*M^2*P*b*r^3 + 2*M*P*b*r^4 + P*b*r^5) / (D * S) := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ x, x = 2*M*(-2*A*M^3*P^3 + 2*A*M^3*P*r^2 - 3*A*M^2*P^3*r + 3*A*M^2*P*r^3 + 2*A*M*P*r^4 + A*P*r^5 + 2*M^3*P^4*b - 2*M^3*P^2*b*r^2 + 3*M^2*P^4*b*r - 4*M^2*P^2*b*r^3 + M^2*b*r^5 - 2*M*P^2*b*r^4 + 2*M*b*r^6 - P^2*b*r^5 + b*r^7) / (D * S) := ⟨_, rfl⟩
  obtain ⟨Ty, hTy⟩ : ∃ x, x = -M^2*Q*(-A*M^2*P^4 + 2*A*M^2*P^2*r^2 - A*M^2*r^4 + 4*A*M*P^2*r^3 - 2*A*M*r^5 + 3*A*P^2*r^4 - A*r^6 + M^2*P^5*b - 2*M^2*P^3*b*r^2 + M^2*P*b*r^4 - 4*M*P^3*b*r^3 + 4*M*P*b*r^5 - 3*P^3*b*r^4 + 3*P*b*r^6) / (r * D * S) := ⟨_, rfl⟩
  obtain ⟨Tz, hTz⟩ : ∃ x, x = 2*M^2*Q^2*(-A*M^2*P^3 + A*M^2*P*r^2 + 4*A*M*P*r^3 + 3*A*P*r^4 + M^2*P^4*b - 2*M^2*P^2*b*r^2 + M^2*b*r^4 - 4*M*P^2*b*r^3 + 2*M*b*r^5 - 3*P^2*b*r^4 + b*r^6) / (r * D * S) := ⟨_, rfl⟩
  obtain ⟨Ey, hEy⟩ : ∃ x, x = -M^2*Q*(2*A*P^2 - A*r^2 - 2*P^3*b + 2*P*b*r^2) / (r ^ 2 * D) := ⟨_, rfl⟩
  obtain ⟨Ez, hEz⟩ : ∃ x, x = 2*M^2*(r ^ 2 - P ^ 2)*(2*A*P - 2*P^2*b + b*r^2) / (r ^ 2 * D) := ⟨_, rfl⟩
  obtain ⟨k1, k2⟩ := ThetaS_kerr (A := A) (b := b) hr.ne' hQ.ne' hD0.ne' hS0.ne' hy eD' eS hLy hLz hTy hTz hEy hEz
  have eQy : y * Qy = (A - Q) / 2 := by linarith
  have fz : (Dz * S - D * Sz) / S ^ 2 = D / S * Lz := by
    rw [hLz, eDz', eSz]; field_simp; subst eD' eS; ring1
  have fy : (Dy * S - D * Sy) / S ^ 2 = D / S * Ly := by
    rw [hLy, eDy', eSy']; field_simp; subst eD' eS; ring1
  have tz : -2 * M ^ 2 * ((rz * Q ^ 2 + (r + M) * (2 * Q * (Q * b))) * D - (r + M) * Q ^ 2 * Dz) / D ^ 2 = S / D * Tz := by
    rw [hTz, eDz', erz]; field_simp; subst eD'; ring1
  have ty : -2 * M ^ 2 * (r + M) * Q ^ 2 / D
      + y * (-2 * M ^ 2 * ((ry * Q ^ 2 + (r + M) * (2 * Q * Qy)) * D - (r + M) * Q ^ 2 * Dy) / D ^ 2) = S / D * Ty := by
    have e : -2 * M ^ 2 * (r + M) * Q ^ 2 / D
        + y * (-2 * M ^ 2 * ((ry * Q ^ 2 + (r + M) * (2 * Q * Qy)) * D - (r + M) * Q ^ 2 * Dy) / D ^ 2)
        = -2 * M ^ 2 * ((ry * (y * Q ^ 2) + (r + M) * (Q * A)) * D - (r + M) * (y * Q ^ 2) * Dy) / D ^ 2 := by
      rw [← c2]; field_simp; ring
    rw [e, eX, hTy, eDy', ery]; field_simp; subst eD'; ring1
  have ez : (Dz * r - 4 * rz * D) / r ^ 5 = D / r ^ 4 * Ez := by
    rw [hEz, eDz', erz]; field_simp; subst eD'; ring1
  have ey : (Dy * r - 4 * ry * D) / r ^ 5 = D / r ^ 4 * Ey := by
    rw [hEy, eDy', ery]; field_simp; subst eD'; ring1
  rw [fz, fy, tz, ty, ez, ey, c2, show Pzy = -Qzz / 2 by linarith, show 2 * y * (Q * b) * Qzy = (Q * b) * (Pzz - Q * b) by
    linear_combination (Q * b) * c4, show 6 * Qy + 4 * y * Qyy = -Qzz from c5, show Q * b + 2 * y * Qzy = Pzz from c4]
  have hG : 0 < A ^ 2 + y * (Q * b) ^ 2 := by positivity
  have hE : 0 < D / r ^ 4 := by positivity
  have hF : 0 < D / S := by positivity
  have hSD : S / D = (D / S)⁻¹ := by rw [inv_div]
  rw [hSD]
  clear * - k1 k2 hG hE hF hQ
  generalize D / S = F at *
  generalize D / r ^ 4 = E at *
  constructor
  · obtain ⟨G, eG⟩ : ∃ G, G = A ^ 2 + y * (Q * b) ^ 2 := ⟨_, rfl⟩
    rw [← eG] at hG ⊢
    have e : ((E * Ez * G + E * (2 * A * Pzz + 2 * y * (Q * b) * Qzz)) * (Q * b)
        - 2 * (E * Ey * G + E * (2 * A * (-Qzz / 2) + (Q * b) ^ 2 + (Q * b) * (Pzz - Q * b))) * A) / (E * G)
        = Ez * (Q * b) - 2 * Ey * A + 2 * Qzz := by
      field_simp; rw [eG]; ring
    rw [e]
    linear_combination (norm := (field_simp; ring1)) k1
  · obtain ⟨G, eG⟩ : ∃ G, G = A ^ 2 + y * (Q * b) ^ 2 := ⟨_, rfl⟩
    rw [← eG] at hG ⊢
    have e : (A * (E * Ez * G + E * (2 * A * Pzz + 2 * y * (Q * b) * Qzz))
        + 2 * y * (Q * b) * (E * Ey * G + E * (2 * A * (-Qzz / 2) + (Q * b) ^ 2 + (Q * b) * (Pzz - Q * b)))) / (E * G)
        = A * Ez + 2 * y * (Q * b) * Ey + 2 * Pzz := by
      field_simp; rw [eG]; ring
    rw [e]
    linear_combination (norm := (field_simp; ring1)) k2

private theorem ThetaS_jump_alg {y z F a ay az Fy Fz R Ry Rz Ryy Ryz Rzz Uy Uz ky kz chy chz E Ey Ez Qyy Qyz Qzz nu c : ℝ}
    (hy : 0 < y) (hS : y + z ^ 2 = 1) (hF : 0 < F) (hR : 0 < R) (hE : 0 < E)
    (x1 : F ^ 2 * (y * az ^ 2 - 4 * (a + y * ay) ^ 2) / (2 * R) - 2 * R * (Fz ^ 2 - 4 * y * Fy ^ 2) / (4 * F ^ 2)
      + (Ez * Rz - 2 * Ey * (R + 2 * y * Ry)) / E + (6 * Ry + 4 * y * Qyy - Qzz) = 0)
    (x2 : 2 * y * F ^ 2 * (a + y * ay) * az / R - 2 * y * R * Fy * Fz / F ^ 2
      + ((R + 2 * y * Ry) * Ez + 2 * y * Rz * Ey) / E - 2 * (Rz + 2 * y * Qyz) = 0)
    (hFy : Fy = F * (2 * Uy)) (hFz : Fz = F * (2 * Uz))
    (hky : ky = Ey / (2 * E) + nu / 2) (hkz : kz = Ez / (2 * E) + nu * z) (hch : chz = 2 * z * chy)
    (n1 : Ryz - Qyz = 2 * z * (Ryy - Qyy)) (n2 : Rzz - Qzz = 2 * z * (Ryz - Qyz))
    (hQ : Qzz + 4 * y * Qyy + 6 * Ry = 0)
    (hL : Rzz + 4 * y * Ryy + 6 * Ry = 8 * c * (4 * y * (y * chy) ^ 2 + (y * chz) ^ 2) / (y * R)) :
    (F ^ 2 * (y * az ^ 2 - 4 * (a + y * ay) ^ 2) / (2 * R) - 2 * R * (Uz ^ 2 - 4 * y * Uy ^ 2)
      + 2 * (kz * Rz - 2 * ky * (R + 2 * y * Ry)) + (6 * Ry + 4 * y * Ryy - Rzz)
      + 8 * c * (y * chz ^ 2 - 4 * (0 + y * chy) ^ 2) / R = 2 * nu * (z * Rz - (R + 2 * y * Ry))) ∧
    (2 * y * F ^ 2 * (a + y * ay) * az / R - 8 * y * R * Uy * Uz
      + 2 * ((R + 2 * y * Ry) * kz + 2 * y * Rz * ky) - 2 * (Rz + 2 * y * Ryz)
      + 32 * c * y * (0 + y * chy) * chz / R = 2 * nu * ((R + 2 * y * Ry) * z + y * Rz)) := by
  have hn : Ryy - Qyy = 8 * c * y * chy ^ 2 / R := by
    have e : 4 * (Ryy - Qyy) = 8 * c * (4 * y * (y * chy) ^ 2 + (y * chz) ^ 2) / (y * R) := by
      rw [← hL]; linear_combination (-4 * (Ryy - Qyy)) * hS - hQ - n2 - 2 * z * n1
    have e2 : 8 * c * (4 * y * (y * chy) ^ 2 + (y * chz) ^ 2) / (y * R) = 32 * c * y * chy ^ 2 / R := by
      rw [hch]; field_simp; linear_combination (32 * c * chy ^ 2) * hS
    rw [e2] at e; linear_combination e / 4
  have n3 : Rzz - Qzz = 4 * z ^ 2 * (Ryy - Qyy) := by rw [n2, n1]; ring
  rw [hn] at n1 n3
  have r1 : Ryy = Qyy + 8 * c * y * chy ^ 2 / R := by linarith
  have r2 : Ryz = Qyz + 2 * z * (8 * c * y * chy ^ 2 / R) := by linarith
  have r3 : Rzz = Qzz + 4 * z ^ 2 * (8 * c * y * chy ^ 2 / R) := by linarith
  subst hFy hFz hky hkz hch r1 r2 r3
  constructor
  · linear_combination (norm := (field_simp; ring1)) x1
  · linear_combination (norm := (field_simp; ring1)) x2

namespace Data

variable {d : Data} {δ ε : ℝ}

/-! ### Kerr in the collar -/

private theorem ThetaS_pos (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hp : 0 ≤ p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) :
    0 < d.P p ^ 2 + p.1 * d.Q p ^ 2 ∧ 0 < d.Q p ∧ 0 < dz d.P p ∧
      0 < (d.P p ^ 2 + p.1 * d.Q p ^ 2) ^ 2 - d.M ^ 2 * p.1 * d.Q p ^ 2 := by
  have hc := hs.collar p hp (by rw [h1]; simpa using hδ.le)
  obtain ⟨c1, c2, -, c4, -, -⟩ := hc
  have hM := h.M_pos
  have hM1 := hs.M_le
  rw [abs_le] at c1 c2 c4
  have hz : p.2 ^ 2 ≤ 1 := by linarith
  have hz1 : -1 ≤ p.2 := by nlinarith
  have hz2 : p.2 ≤ 1 := by nlinarith
  have hQ : 98 / 100 ≤ d.Q p ^ 2 := by nlinarith
  have hP : p.2 ^ 2 - 2 / 100 ≤ d.P p ^ 2 := by
    have e : d.P p ^ 2 = p.2 ^ 2 + 2 * p.2 * (d.P p - p.2) + (d.P p - p.2) ^ 2 := by ring
    have : -(1 / 100) ≤ p.2 * (d.P p - p.2) := by
      have h2 : |p.2 * (d.P p - p.2)| ≤ 1 * (1 / 100) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨hz1, hz2⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) zero_le_one
      linarith [(abs_le.1 h2).1]
    nlinarith [sq_nonneg (d.P p - p.2)]
  have hyQ : 98 / 100 * p.1 ≤ p.1 * d.Q p ^ 2 := by nlinarith
  have hN : 9 / 10 ≤ d.P p ^ 2 + p.1 * d.Q p ^ 2 := by linarith [sq_nonneg p.2]
  have hX : p.1 * d.Q p ^ 2 ≤ d.P p ^ 2 + p.1 * d.Q p ^ 2 := by linarith [sq_nonneg (d.P p)]
  have hX0 : 0 ≤ p.1 * d.Q p ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  generalize d.P p ^ 2 + p.1 * d.Q p ^ 2 = N at *
  generalize hXe : p.1 * d.Q p ^ 2 = X at *
  have hM2 : d.M ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hM.le (hM1.trans hε) 2
    linarith
  have : d.M ^ 2 * p.1 * d.Q p ^ 2 = d.M ^ 2 * X := by rw [← hXe]; ring
  rw [this]
  have a1 := mul_le_mul hM2 hX hX0 (by norm_num : (0:ℝ) ≤ 1 / 100)
  have a2 := mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ N)
  have a3 : N ^ 2 = N * N := by ring
  linarith

/-- First jets of `ρ`, `F_K`, `α_K`, `E_K` where they are regular. -/
private theorem ThetaS_jets (h : d.IsSol δ) {p : Pt} (hN : 0 < d.P p ^ 2 + p.1 * d.Q p ^ 2)
    (hD : 0 < (d.P p ^ 2 + p.1 * d.Q p ^ 2) ^ 2 - d.M ^ 2 * p.1 * d.Q p ^ 2) :
    ∃ r ry rz : ℝ, 0 < r ∧ r ^ 2 = d.P p ^ 2 + p.1 * d.Q p ^ 2 ∧ d.rho p = r ∧
      2 * r * ry = 2 * d.P p * dy d.P p + d.Q p ^ 2 + 2 * p.1 * d.Q p * dy d.Q p ∧
      2 * r * rz = 2 * d.P p * dz d.P p + 2 * p.1 * d.Q p * dz d.Q p ∧
      ∀ D S Dy Dz Sy Sz : ℝ, D = r ^ 4 - d.M ^ 2 * p.1 * d.Q p ^ 2 → S = r ^ 2 * (r + d.M) ^ 2 + d.M ^ 2 * d.P p ^ 2 →
      Dy = 4 * r ^ 3 * ry - d.M ^ 2 * (d.Q p ^ 2 + 2 * p.1 * d.Q p * dy d.Q p) →
      Dz = 4 * r ^ 3 * rz - d.M ^ 2 * (2 * p.1 * d.Q p * dz d.Q p) →
      Sy = (2 * r * (r + d.M) ^ 2 + 2 * r ^ 2 * (r + d.M)) * ry + 2 * d.M ^ 2 * d.P p * dy d.P p →
      Sz = (2 * r * (r + d.M) ^ 2 + 2 * r ^ 2 * (r + d.M)) * rz + 2 * d.M ^ 2 * d.P p * dz d.P p →
      0 < D ∧ 0 < S ∧ d.FK p = D / S ∧ d.aK p = -2 * d.M ^ 2 * (r + d.M) * d.Q p ^ 2 / D ∧
      d.EK p = D / r ^ 4 * (dz d.P p ^ 2 + p.1 * dz d.Q p ^ 2) ∧
      ThetaS_J d.FK p ((Dy * S - D * Sy) / S ^ 2) ((Dz * S - D * Sz) / S ^ 2) ∧
      ThetaS_J d.aK p (-2 * d.M ^ 2 * ((ry * d.Q p ^ 2 + (r + d.M) * (2 * d.Q p * dy d.Q p)) * D
          - (r + d.M) * d.Q p ^ 2 * Dy) / D ^ 2)
        (-2 * d.M ^ 2 * ((rz * d.Q p ^ 2 + (r + d.M) * (2 * d.Q p * dz d.Q p)) * D
          - (r + d.M) * d.Q p ^ 2 * Dz) / D ^ 2) ∧
      ThetaS_J d.EK p ((Dy * r - 4 * ry * D) / r ^ 5 * (dz d.P p ^ 2 + p.1 * dz d.Q p ^ 2)
          + D / r ^ 4 * (2 * dz d.P p * dy (dz d.P) p + dz d.Q p ^ 2 + 2 * p.1 * dz d.Q p * dy (dz d.Q) p))
        ((Dz * r - 4 * rz * D) / r ^ 5 * (dz d.P p ^ 2 + p.1 * dz d.Q p ^ 2)
          + D / r ^ 4 * (2 * dz d.P p * dz (dz d.P) p + 2 * p.1 * dz d.Q p * dz (dz d.Q) p)) := by
  have hr : 0 < Real.sqrt (d.P p ^ 2 + p.1 * d.Q p ^ 2) := Real.sqrt_pos.2 hN
  have hr2 : Real.sqrt (d.P p ^ 2 + p.1 * d.Q p ^ 2) ^ 2 = d.P p ^ 2 + p.1 * d.Q p ^ 2 := Real.sq_sqrt hN.le
  have jP := ThetaS_of_smooth h.smP p
  have jQ := ThetaS_of_smooth h.smQ p
  have jPz := ThetaS_of_smooth (dz_smooth h.smP) p
  have jQz := ThetaS_of_smooth (dz_smooth h.smQ) p
  have jy : ThetaS_J (fun q : Pt => q.1) p 1 0 := ThetaS_J.fst'
  have jM : ThetaS_J (fun _ : Pt => d.M) p 0 0 := ThetaS_J.cst _
  have jM2 : ThetaS_J (fun _ : Pt => d.M ^ 2) p 0 0 := ThetaS_J.cst _
  have jrho : ThetaS_J d.rho p _ _ := ((jP.pow 2).add (jy.mul (jQ.pow 2))).sqrt hN.ne'
  set r := Real.sqrt (d.P p ^ 2 + p.1 * d.Q p ^ 2) with hrdef
  have hrho : d.rho p = r := rfl
  refine ⟨r, (2 * d.P p * dy d.P p + d.Q p ^ 2 + 2 * p.1 * d.Q p * dy d.Q p) / (2 * r),
    (2 * d.P p * dz d.P p + 2 * p.1 * d.Q p * dz d.Q p) / (2 * r), hr, hr2, hrho, by field_simp, by field_simp, ?_⟩
  replace jrho := jrho.congr
    (a' := (2 * d.P p * dy d.P p + d.Q p ^ 2 + 2 * p.1 * d.Q p * dy d.Q p) / (2 * r))
    (b' := (2 * d.P p * dz d.P p + 2 * p.1 * d.Q p * dz d.Q p) / (2 * r))
    (by norm_num; ring) (by norm_num; ring)
  generalize (2 * d.P p * dy d.P p + d.Q p ^ 2 + 2 * p.1 * d.Q p * dy d.Q p) / (2 * r) = ry at *
  generalize (2 * d.P p * dz d.P p + 2 * p.1 * d.Q p * dz d.Q p) / (2 * r) = rz at *
  intro D S Dy Dz Sy Sz eD eS eDy eDz eSy eSz
  have hD0 : 0 < D := by
    rw [eD, show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; exact hD
  have hM := h.M_pos
  have hS0 : 0 < S := by rw [eS]; positivity
  have jD : ThetaS_J (fun q => d.rho q ^ 4 - d.M ^ 2 * q.1 * d.Q q ^ 2) p Dy Dz :=
    ((jrho.pow 4).sub ((jM2.mul jy).mul (jQ.pow 2))).congr (by rw [eDy, hrho]; norm_num; ring)
      (by rw [eDz, hrho]; norm_num; ring)
  have jS : ThetaS_J (fun q => d.rho q ^ 2 * (d.rho q + d.M) ^ 2 + d.M ^ 2 * d.P q ^ 2) p Sy Sz :=
    (((jrho.pow 2).mul ((jrho.add jM).pow 2)).add (jM2.mul (jP.pow 2))).congr (by rw [eSy, hrho]; norm_num; ring)
      (by rw [eSz, hrho]; norm_num; ring)
  have vD : d.rho p ^ 4 - d.M ^ 2 * p.1 * d.Q p ^ 2 = D := by rw [hrho, eD]
  have vS : d.rho p ^ 2 * (d.rho p + d.M) ^ 2 + d.M ^ 2 * d.P p ^ 2 = S := by rw [hrho, eS]
  have jr4 := jrho.pow 4
  have jG : ThetaS_J (fun q => dz d.P q ^ 2 + q.1 * dz d.Q q ^ 2) p _ _ := (jPz.pow 2).add (jy.mul (jQz.pow 2))
  have jc : ThetaS_J (fun _ : Pt => -2 * d.M ^ 2) p 0 0 := ThetaS_J.cst _
  have j1 : ThetaS_J (fun _ : Pt => (1:ℝ)) p 0 0 := ThetaS_J.cst _
  refine ⟨hD0, hS0, by rw [Data.FK, vD, vS], by rw [Data.aK, vD, hrho], ?_, ?_, ?_, ?_⟩
  · rw [Data.EK, hrho, eD]; field_simp
  · have := jD.div jS (by rw [vS]; exact hS0.ne')
    exact this.congr (by rw [vD, vS]) (by rw [vD, vS])
  · have := ((jc.mul (jrho.add jM)).mul (jQ.pow 2)).div jD (by rw [vD]; exact hD0.ne')
    exact this.congr (by rw [vD, hrho]; norm_num; ring) (by rw [vD, hrho]; norm_num; ring)
  · have := (j1.sub (((jM2.mul jy).mul (jQ.pow 2)).div jr4 (by rw [hrho]; positivity))).mul jG
    refine this.congr ?_ ?_
    · rw [hrho, eDy, eD]; norm_num; field_simp; ring
    · rw [hrho, eDz, eD]; norm_num; field_simp; ring

/-- Cauchy-Riemann equations and their derivatives. -/
private theorem ThetaS_CR (h : d.IsSol δ) (hδ : 0 < δ) {p : Pt} (hp : 0 < p.1) (h1 : p.1 + p.2 ^ 2 = 1) :
    dy d.P p = -dz d.Q p / 2 ∧ d.Q p + 2 * p.1 * dy d.Q p = dz d.P p ∧
    2 * dy (dz d.P) p = -dz (dz d.Q) p ∧ dz d.Q p + 2 * p.1 * dy (dz d.Q) p = dz (dz d.P) p ∧
    6 * dy d.Q p + 4 * p.1 * dy (dy d.Q) p = -dz (dz d.Q) p := by
  have ev : ∀ᶠ q : Pt in nhds p, 0 < q.1 ∧ |q.1 + q.2 ^ 2 - 1| < δ := by
    have c1 : ContinuousAt (fun q : Pt => q.1) p := by fun_prop
    have c2 : ContinuousAt (fun q : Pt => |q.1 + q.2 ^ 2 - 1|) p := by fun_prop
    exact (c1.eventually_const_lt hp).and (c2.eventually_lt_const (by simpa [h1] using hδ))
  have e1 : (fun q => 2 * dy d.P q) =ᶠ[nhds p] fun q => (-1) * dz d.Q q := by
    filter_upwards [ev] with q hq; rw [h.cr1 q hq.1.le hq.2]; ring
  have e2 : (fun q : Pt => d.Q q + 2 * q.1 * dy d.Q q) =ᶠ[nhds p] fun q => dz d.P q := by
    filter_upwards [ev] with q hq using h.cr2 q hq.1.le hq.2
  have j2 : ThetaS_J (fun _ : Pt => (2:ℝ)) p 0 0 := ThetaS_J.cst _
  have jm : ThetaS_J (fun _ : Pt => (-1:ℝ)) p 0 0 := ThetaS_J.cst _
  have jy : ThetaS_J (fun q : Pt => q.1) p 1 0 := ThetaS_J.fst'
  have jQ := ThetaS_of_smooth h.smQ p
  have jQy := ThetaS_of_smooth (dy_smooth h.smQ) p
  have l1 := j2.mul (ThetaS_of_smooth (dy_smooth h.smP) p)
  have r1 := jm.mul (ThetaS_of_smooth (dz_smooth h.smQ) p)
  have l2 := jQ.add ((j2.mul jy).mul jQy)
  have r2 := ThetaS_of_smooth (dz_smooth h.smP) p
  have z1 : dz (fun q => 2 * dy d.P q) p = dz (fun q => (-1) * dz d.Q q) p := by rw [dz, dz, e1.fderiv_eq]
  have y2 : dy (fun q : Pt => d.Q q + 2 * q.1 * dy d.Q q) p = dy (dz d.P) p := by rw [dy, dy, e2.fderiv_eq]
  have z2 : dz (fun q : Pt => d.Q q + 2 * q.1 * dy d.Q q) p = dz (dz d.P) p := by rw [dz, dz, e2.fderiv_eq]
  rw [l1.dz_eq, r1.dz_eq] at z1
  rw [l2.dy_eq] at y2
  rw [l2.dz_eq] at z2
  rw [← dy_dz h.smP] at z1
  rw [← dy_dz h.smQ] at z2
  have a1 := e1.self_of_nhds
  have a2 := e2.self_of_nhds
  simp only at a1 a2 z1 y2 z2
  refine ⟨by linarith, a2, by linarith, by linarith, by linarith⟩

theorem ext_theta (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hp : 0 < p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) :
    d.FK p ^ 2 * (p.1 * dz d.aK p ^ 2 - 4 * (d.aK p + p.1 * dy d.aK p) ^ 2) / (2 * d.Q p)
      - 2 * d.Q p * (dz d.FK p ^ 2 - 4 * p.1 * dy d.FK p ^ 2) / (4 * d.FK p ^ 2)
      + (dz d.EK p * dz d.Q p - 2 * dy d.EK p * (d.Q p + 2 * p.1 * dy d.Q p)) / d.EK p
      + (6 * dy d.Q p + 4 * p.1 * dy (dy d.Q) p - dz (dz d.Q) p) = 0 ∧
    2 * p.1 * d.FK p ^ 2 * (d.aK p + p.1 * dy d.aK p) * dz d.aK p / d.Q p
      - 2 * p.1 * d.Q p * dy d.FK p * dz d.FK p / d.FK p ^ 2
      + ((d.Q p + 2 * p.1 * dy d.Q p) * dz d.EK p + 2 * p.1 * dz d.Q p * dy d.EK p) / d.EK p
      - 2 * (dz d.Q p + 2 * p.1 * dy (dz d.Q) p) = 0 := by
  obtain ⟨hN, hQ, hA, hD⟩ := ThetaS_pos h hδ hs hε hp.le h1
  obtain ⟨r, ry, rz, hr, hr2, -, hry, hrz, H⟩ := ThetaS_jets h hN hD
  obtain ⟨c1, c2, c3, c4, c5⟩ := ThetaS_CR h hδ hp h1
  have H' := fun D S Dy Dz Sy Sz eD eS eDy eDz eSy eSz =>
    And.intro (H D S Dy Dz Sy Sz eD eS eDy eDz eSy eSz) (fun hD0 hS0 =>
      ThetaS_ext_alg hp hr hQ hA hr2 hD0 hS0 hry hrz eD eS eDy eDz eSy eSz c1 c2 c3 c4 c5)
  obtain ⟨⟨hD0, hS0, vF, va, vE, jF, ja, jE⟩, K⟩ := H' _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  rw [jF.dy_eq, jF.dz_eq, ja.dy_eq, ja.dz_eq, jE.dy_eq, jE.dz_eq, vF, va, vE]
  exact K hD0 hS0

private theorem ThetaS_diff (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hp : 0 ≤ p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) :
    DifferentiableAt ℝ d.FK p ∧ DifferentiableAt ℝ d.aK p ∧ DifferentiableAt ℝ d.EK p ∧ 0 < d.EK p := by
  obtain ⟨hN, hQ, hA, hD⟩ := ThetaS_pos h hδ hs hε hp h1
  obtain ⟨r, ry, rz, hr, hr2, -, hry, hrz, H⟩ := ThetaS_jets h hN hD
  obtain ⟨hD0, hS0, vF, va, vE, jF, ja, jE⟩ := H _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  refine ⟨jF.diff, ja.diff, jE.diff, ?_⟩
  rw [vE]
  have := mul_nonneg hp (sq_nonneg (dz d.Q p))
  have := pow_pos hA 2
  exact mul_pos (div_pos hD0 (by positivity)) (by linarith)

private theorem ThetaS_grad {f g : Pt → ℝ}
    (hf : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → DifferentiableAt ℝ f p)
    (hg : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → DifferentiableAt ℝ g p)
    (h0 : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → f p = g p ∧ rad f p = rad g p) {p : Pt} (hp : 0 < p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) : dy f p = dy g p ∧ dz f p = dz g p := by
  have j := fun q h2 h3 => (ThetaS_J.of_diff (hf q h2 h3)).sub (ThetaS_J.of_diff (hg q h2 h3))
  have := grad_of_rad (N := fun q => f q - g q) (fun q h2 h3 => (j q h2 h3).diff) (fun q h2 h3 => by
    refine ⟨sub_eq_zero.2 (h0 q h2 h3).1, ?_⟩
    have e := (h0 q h2 h3).2
    simp only [rad] at e ⊢
    rw [(j q h2 h3).dy_eq, (j q h2 h3).dz_eq]; linarith) hp h1
  rw [(j p hp.le h1).dy_eq, (j p hp.le h1).dz_eq] at this
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- The equation for `β` on `S`, by continuity. -/
private theorem ThetaS_eqY (h : d.IsSol δ) {p : Pt} (hp : 0 < p.1) (h1 : p.1 + p.2 ^ 2 = 1) :
    Lap 4 d.β p = 8 * Real.pi * gdot d.ψ d.ψ p / (p.1 * d.R p) := by
  have hR : 0 < d.R p := h.R_pos p
  have hFp : ∀ q, 0 < d.F q := fun q => Real.exp_pos _
  have hmp : 0 < d.m p := Real.exp_pos _
  have hY : 0 < d.Ysq p := by unfold Ysq; positivity
  have c1 : Continuous fun q : Pt => q.1 := continuous_fst
  have cU := h.smU.continuous
  have ck := h.smk.continuous
  have cα := h.smα.continuous
  have cR : Continuous d.R := continuous_const.add h.smβ.continuous
  have cF : Continuous d.F := (continuous_const.mul cU).rexp
  have cm : Continuous d.m := ((continuous_const.mul ck).sub (continuous_const.mul cU)).rexp
  have cψ : Continuous d.ψ := c1.mul h.smχ.continuous
  have com : Continuous d.om := c1.mul cα
  have cY : Continuous d.Ysq := c1.mul (cR.pow 2)
  have cwt : Continuous d.wt := (h.smWt.continuous_deriv (by simp)).comp cψ
  have cwp : Continuous d.wp := (h.smWp.continuous_deriv (by simp)).comp cψ
  have cWt : Continuous fun q => d.Wt (d.ψ q) := h.smWt.continuous.comp cψ
  have cWp : Continuous fun q => d.Wp (d.ψ q) := h.smWp.continuous.comp cψ
  have cv : Continuous d.v := cwp.add (com.mul cwt)
  have cV : Continuous d.V := cWp.add (com.mul cWt)
  have cww : ContinuousAt d.ww p :=
    ((cwt.pow 2).neg.continuousAt.div cF.continuousAt (hFp p).ne').add
      ((cF.mul (cv.pow 2)).continuousAt.div cY.continuousAt hY.ne')
  have cWW : ContinuousAt d.WW p :=
    ((cWt.pow 2).neg.continuousAt.div cF.continuousAt (hFp p).ne').add
      ((cF.mul (cV.pow 2)).continuousAt.div cY.continuousAt hY.ne')
  have cL : Continuous (Lap 4 d.β) :=
    ((dz_smooth (dz_smooth h.smβ)).continuous.add
      ((continuous_const.mul c1).mul (dy_smooth (dy_smooth h.smβ)).continuous)).add
      (continuous_const.mul (dy_smooth h.smβ).continuous)
  have cΦ : ContinuousAt (fun q => Lap 4 d.β q + 8 * Real.pi * d.m q * d.R q * (d.ww q + d.eps)
      - 128 * Real.pi ^ 2 * d.m q * d.WW q / (q.1 * d.R q)) p :=
    (cL.continuousAt.add (((continuous_const.mul cm).mul cR).continuousAt.mul (cww.add continuousAt_const))).sub
      (((continuous_const.mul cm).continuousAt.mul cWW).div (c1.mul cR).continuousAt (by positivity))
  have cγ : Filter.Tendsto (fun t : ℝ => ((p.1 * (1 - t), p.2) : Pt)) (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    have : ContinuousAt (fun t : ℝ => ((p.1 * (1 - t), p.2) : Pt)) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [sub_zero, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (0:ℝ) = (fun q => Lap 4 d.β q
      + 8 * Real.pi * d.m q * d.R q * (d.ww q + d.eps)
      - 128 * Real.pi ^ 2 * d.m q * d.WW q / (q.1 * d.R q)) (p.1 * (1 - t), p.2) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have : 0 < p.1 * t := mul_pos hp ht.1
    exact (h.eqY (p.1 * (1 - t), p.2) (mul_pos hp (by linarith [ht.2])) (by simp only; nlinarith)).symm
  have key := tendsto_nhds_unique (cΦ.tendsto.comp cγ) (tendsto_const_nhds.congr' ev)
  have hψ : d.ψ p = 0 := by rw [ψ, h.bχ p hp.le h1, mul_zero]
  have hWW : d.WW p = 0 := by simp [WW, V, hψ, h.Wt0, h.Wp0]
  have hww : d.ww p + d.eps = -(gdot d.ψ d.ψ p / (d.m p * d.Ysq p)) := by
    have := h.bp p hp h1
    unfold twoP at this; linarith
  rw [hWW, hww, Ysq] at key
  have e : 8 * Real.pi * d.m p * d.R p * -(gdot d.ψ d.ψ p / (d.m p * (p.1 * d.R p ^ 2)))
      = -(8 * Real.pi * gdot d.ψ d.ψ p / (p.1 * d.R p)) := by field_simp
  rw [e] at key
  simp only [mul_zero, zero_div, sub_zero] at key
  linarith

theorem th_jump (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hp : 0 < p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) :
    p.2 * d.Bh p - p.1 * d.Ah p = 2 * d.nu p * (d.R p + 2 * p.1 * dy d.R p) ∧
    p.2 * d.Ah p + d.Bh p = 2 * d.nu p * dz d.R p := by
  obtain ⟨x1, x2⟩ := ext_theta h hδ hs hε hp h1
  obtain ⟨-, -, -, -, c5⟩ := ThetaS_CR h hδ hp h1
  have hE := (ThetaS_diff h hδ hs hε hp.le h1).2.2.2
  have smF : ContDiff ℝ ∞ d.F := (contDiff_const.mul h.smU).exp
  have sme : ContDiff ℝ ∞ fun q => Real.exp (2 * d.k q) := (contDiff_const.mul h.smk).exp
  have smR : ContDiff ℝ ∞ d.R := contDiff_const.add h.smβ
  have df : ∀ {f : Pt → ℝ}, ContDiff ℝ ∞ f → ∀ q, DifferentiableAt ℝ f q := fun hf q => hf.differentiable (by simp) q
  -- first derivatives
  have gF := ThetaS_grad (fun q _ _ => df smF q) (fun q h2 h3 => (ThetaS_diff h hδ hs hε h2 h3).1) h.bU hp h1
  have gα := ThetaS_grad (fun q _ _ => df h.smα q) (fun q h2 h3 => (ThetaS_diff h hδ hs hε h2 h3).2.1) h.bα hp h1
  have gR : ∀ q : Pt, 0 < q.1 → q.1 + q.2 ^ 2 = 1 → dy d.R q = dy d.Q q ∧ dz d.R q = dz d.Q q := fun q h2 h3 =>
    ThetaS_grad (fun q _ _ => df smR q) (fun q _ _ => df h.smQ q) h.bβ h2 h3
  have Fy : dy d.F p = d.F p * (2 * dy d.U p) := by
    show dy (fun q => Real.exp (2 * d.U q)) p = _
    rw [dy_exp (contDiff_const.mul h.smU), dy_mul contDiff_const h.smU, dy_cst, zero_mul, zero_add]; rfl
  have Fz : dz d.F p = d.F p * (2 * dz d.U p) := by
    show dz (fun q => Real.exp (2 * d.U q)) p = _
    rw [dz_exp (contDiff_const.mul h.smU), dz_mul contDiff_const h.smU, dz_cst, zero_mul, zero_add]; rfl
  -- second derivatives of `R`
  have hyy := ThetaS_of_smooth (dy_smooth smR) p
  have n1 := ThetaS_tang (g := fun q => dy d.R q - dy d.Q q)
    ((df (dy_smooth smR) p).sub (df (dy_smooth h.smQ) p)) hp h1 fun q h2 h3 => sub_eq_zero.2 (gR q h2 h3).1
  have n2 := ThetaS_tang (g := fun q => dz d.R q - dz d.Q q)
    ((df (dz_smooth smR) p).sub (df (dz_smooth h.smQ) p)) hp h1 fun q h2 h3 => sub_eq_zero.2 (gR q h2 h3).2
  have j1 := (ThetaS_of_smooth (dy_smooth smR) p).sub (ThetaS_of_smooth (dy_smooth h.smQ) p)
  have j2 := (ThetaS_of_smooth (dz_smooth smR) p).sub (ThetaS_of_smooth (dz_smooth h.smQ) p)
  rw [j1.dy_eq, j1.dz_eq, ← dy_dz smR, ← dy_dz h.smQ] at n1
  rw [j2.dy_eq, j2.dz_eq] at n2
  -- `k`
  have n3 := ThetaS_tang (g := fun q => Real.exp (2 * d.k q) - d.EK q)
    ((df sme p).sub (ThetaS_diff h hδ hs hε hp.le h1).2.2.1) hp h1 fun q h2 h3 => sub_eq_zero.2 (h.bk q h2.le h3)
  have j3 := (ThetaS_of_smooth sme p).sub (ThetaS_J.of_diff (ThetaS_diff h hδ hs hε hp.le h1).2.2.1)
  rw [j3.dy_eq, j3.dz_eq, dy_exp (contDiff_const.mul h.smk), dz_exp (contDiff_const.mul h.smk),
    dy_mul contDiff_const h.smk, dz_mul contDiff_const h.smk, dy_cst, dz_cst, h.bk p hp.le h1] at n3
  have m1 : dz d.k p - dz d.EK p / (2 * d.EK p) = 2 * p.2 * (dy d.k p - dy d.EK p / (2 * d.EK p)) := by
    field_simp; linear_combination n3
  have m2 : d.nu p = 2 * (dy d.k p - dy d.EK p / (2 * d.EK p)) := by
    have : d.nu p = 2 * p.1 * (dy d.k p - dy d.EK p / (2 * d.EK p)) + p.2 * (dz d.k p - dz d.EK p / (2 * d.EK p)) := by
      simp only [nu, rad]; field_simp; ring
    rw [this, m1]; linear_combination 2 * (dy d.k p - dy d.EK p / (2 * d.EK p)) * h1
  -- `χ`
  have hχ := h.bχ p hp.le h1
  have n4 := ThetaS_tang (df h.smχ p) hp h1 fun q h2 h3 => h.bχ q h2.le h3
  have hL := ThetaS_eqY h hp h1
  obtain ⟨p1, p2, -⟩ := jet_ymul h.smχ p
  have hL' : dz (dz d.R) p + 4 * p.1 * dy (dy d.R) p + 6 * dy d.R p
      = 8 * Real.pi * (4 * p.1 * (p.1 * dy d.χ p) ^ 2 + (p.1 * dz d.χ p) ^ 2) / (p.1 * d.R p) := by
    have e1 : dy d.R = dy d.β := (jet_R h.smβ).1
    have e2 : dz d.R = dz d.β := (jet_R h.smβ).2
    have p1' : dy d.ψ p = p.1 * dy d.χ p := by
      show dy (fun q : Pt => q.1 * d.χ q) p = _
      rw [p1, hχ, zero_add]
    have p2' : dz d.ψ p = p.1 * dz d.χ p := p2
    rw [e1, e2, show 4 * p.1 * (p.1 * dy d.χ p) ^ 2 + (p.1 * dz d.χ p) ^ 2 = gdot d.ψ d.ψ p by
      rw [gdot, p1', p2']; ring, ← hL, Lap]
    ring
  rw [← (h.bU p hp.le h1).1, ← (h.bα p hp.le h1).1, ← (h.bβ p hp.le h1).1, ← gF.1, ← gF.2, ← gα.1, ← gα.2,
    ← (gR p hp h1).1, ← (gR p hp h1).2] at x1 x2
  rw [← (gR p hp h1).1] at c5
  obtain ⟨a1, a2⟩ := ThetaS_jump_alg hp h1 (Real.exp_pos _ : 0 < d.F p) (h.R_pos p) hE x1 x2 Fy Fz
    (by rw [m2]; ring : dy d.k p = dy d.EK p / (2 * d.EK p) + d.nu p / 2)
    (by rw [m2]; linear_combination m1 : dz d.k p = dz d.EK p / (2 * d.EK p) + d.nu p * p.2) n4 n1 n2 (by linarith) hL'
  have b1 : d.Ah p = 2 * d.nu p * (p.2 * dz d.R p - (d.R p + 2 * p.1 * dy d.R p)) := by rw [Ah, hχ]; exact a1
  have b2 : d.Bh p = 2 * d.nu p * ((d.R p + 2 * p.1 * dy d.R p) * p.2 + p.1 * dz d.R p) := by rw [Bh, hχ]; exact a2
  rw [b1, b2]
  constructor
  · linear_combination 2 * d.nu p * (d.R p + 2 * p.1 * dy d.R p) * h1
  · linear_combination 2 * d.nu p * dz d.R p * h1

end Data

end

end KerrPerfectFluid
