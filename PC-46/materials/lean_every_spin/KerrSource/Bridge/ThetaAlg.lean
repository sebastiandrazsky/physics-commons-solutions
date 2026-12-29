import Mathlib

/-! `N, D, H`: `e^{2U} = N / D`, `e^{2k} = N / H`. `L*, T*, E*`: logarithmic derivatives of `e^{2U}`, `e^{2U} ∂ω`, logarithmic derivatives of `e^{2k}`. -/

namespace KerrPerfectFluid

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem ThetaS_Fy {r P Q M a A b N D H ry Ly : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : ry = r * Q * (r ^ 2 * A - P * (r ^ 2 + (a ^ 2 - M ^ 2)) * b) / (2 * H))
    (h : Ly = (-M*Q*r^3*(-A*M^2*r^4 + 2*A*M*P^2*a^2*r - 2*A*M*r^5 + 3*A*P^2*a^2*r^2 - A*r^6 - M^4*P*b*r^2 - 2*M^3*P*b*r^3 + M^2*P^3*a^2*b + M^2*P*a^2*b*r^2 - 2*M*P^3*a^2*b*r + 4*M*P*a^2*b*r^3 + 2*M*P*b*r^5 - P^3*a^4*b - 3*P^3*a^2*b*r^2 + 3*P*a^2*b*r^4 + P*b*r^6)) / (N * D * H)) :
    (((4 * r ^ 3 - 2 * M ^ 2 * r) * ry + 2 * a ^ 2 * P * (-(Q * b) / 2)) * D - N * ((2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * ry + 2 * a ^ 2 * P * (-(Q * b) / 2))) / D ^ 2 = N / D * Ly := by
  rw [h, hr1]; field_simp; subst hN hD hH; ring1

theorem ThetaS_Fz {r P Q M a A b N D H rz Lz : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : rz = r * (r ^ 2 + (a ^ 2 - M ^ 2)) * ((r ^ 2 - P ^ 2) * b + P * A) / H)
    (h : Lz = (2*M*r^2*(-A*M^4*P*r^3 - 2*A*M^3*P*r^4 + A*M^2*P^3*a^2*r + A*M^2*P*a^2*r^3 - 2*A*M*P^3*a^2*r^2 + 4*A*M*P*a^2*r^4 + 2*A*M*P*r^6 - A*P^3*a^4*r - 3*A*P^3*a^2*r^3 + 3*A*P*a^2*r^5 + A*P*r^7 + M^4*P^2*b*r^3 - M^4*b*r^5 - 2*M^3*P^4*a^2*b + 2*M^3*P^2*a^2*b*r^2 + 2*M^3*P^2*b*r^4 - 2*M^3*b*r^6 - 3*M^2*P^4*a^2*b*r + 2*M^2*P^2*a^2*b*r^3 + M^2*a^2*b*r^5 + 2*M*P^4*a^4*b + 2*M*P^4*a^2*b*r^2 - 2*M*P^2*a^4*b*r^2 - 4*M*P^2*a^2*b*r^4 - 2*M*P^2*b*r^6 + 2*M*a^2*b*r^6 + 2*M*b*r^8 + 3*P^4*a^4*b*r + 3*P^4*a^2*b*r^3 - 3*P^2*a^4*b*r^3 - 4*P^2*a^2*b*r^5 - P^2*b*r^7 + a^2*b*r^7 + b*r^9)) / (N * D * H)) :
    (((4 * r ^ 3 - 2 * M ^ 2 * r) * rz + 2 * a ^ 2 * P * A) * D - N * ((2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * rz + 2 * a ^ 2 * P * A)) / D ^ 2 = N / D * Lz := by
  rw [h, hr1]; field_simp; subst hN hD hH; ring1

theorem ThetaS_Ey {r P Q M a A b N D H ry Ey : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : ry = r * Q * (r ^ 2 * A - P * (r ^ 2 + (a ^ 2 - M ^ 2)) * b) / (2 * H))
    (h : Ey = (-M^2*Q*r^4*(-A*M^2*P^2 + A*P^2*a^2 + 2*A*P^2*r^2 - A*r^4 + 2*M^2*P^3*b - 2*M^2*P*b*r^2 - 2*P^3*a^2*b - 2*P^3*b*r^2 + 2*P*a^2*b*r^2 + 2*P*b*r^4)) / (N * H^2)) :
    (((4 * r ^ 3 - 2 * M ^ 2 * r) * ry + 2 * a ^ 2 * P * (-(Q * b) / 2)) * H - N * (4 * r ^ 3 * ry + 2 * (a ^ 2 - M ^ 2) * P * (-(Q * b) / 2))) / H ^ 2 = N / H * Ey := by
  rw [h, hr1]; field_simp; subst hN hD hH; ring1

theorem ThetaS_Ez {r P Q M a A b N D H rz Ez : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : rz = r * (r ^ 2 + (a ^ 2 - M ^ 2)) * ((r ^ 2 - P ^ 2) * b + P * A) / H)
    (h : Ez = (2*M^2*r^2*(-P + r)*(P + r)*(-M^2 + a^2 + r^2)*(2*A*P*r^2 + M^2*P^2*b - P^2*a^2*b - 2*P^2*b*r^2 + b*r^4)) / (N * H^2)) :
    (((4 * r ^ 3 - 2 * M ^ 2 * r) * rz + 2 * a ^ 2 * P * A) * H - N * (4 * r ^ 3 * rz + 2 * (a ^ 2 - M ^ 2) * P * A)) / H ^ 2 = N / H * Ez := by
  rw [h, hr1]; field_simp; subst hN hD hH; ring1

theorem ThetaS_Tz {r P Q M a A b N D H s X rz Tz : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hs0 : s ≠ 0) (hs : s = r ^ 2 + (a ^ 2 - M ^ 2)) (hX : X = s * (r ^ 2 - P ^ 2) / r ^ 2)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : rz = r * (r ^ 2 + (a ^ 2 - M ^ 2)) * ((r ^ 2 - P ^ 2) * b + P * A) / H)
    (h : Tz = (2*M*Q^2*a*r^3*(A*M^2*P*r^2 + 4*A*M*P*r^3 - A*P^3*a^2 + 3*A*P*r^4 + 2*M^3*P^2*b*r + M^2*P^2*b*r^2 + M^2*b*r^4 - 2*M*P^2*a^2*b*r - 4*M*P^2*b*r^3 + 2*M*b*r^5 + P^4*a^2*b - 3*P^2*a^2*b*r^2 - 3*P^2*b*r^4 + b*r^6)) / (N * D * H)) :
    -2 * a * M * ((rz * Q ^ 2 + (r + M) * (2 * Q * (Q * b))) * (N * s / r ^ 2) - (r + M) * Q ^ 2 * (4 * r * s * rz - a ^ 2 * (2 * X * b))) / (N * s / r ^ 2) ^ 2 = D / N * Tz := by
  rw [← hs] at hr1
  rw [h, hr1, hX]; field_simp; subst hs hN hD hH; ring1

theorem ThetaS_Ty {r P Q M a A b N D H s X ry Ty : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hs0 : s ≠ 0) (hs : s = r ^ 2 + (a ^ 2 - M ^ 2)) (hX : X = s * (r ^ 2 - P ^ 2) / r ^ 2)
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hr1 : ry = r * Q * (r ^ 2 * A - P * (r ^ 2 + (a ^ 2 - M ^ 2)) * b) / (2 * H))
    (h : Ty = (-M*Q*a*r*(-2*A*M^3*P^2*r^3 - A*M^2*P^2*r^4 - A*M^2*r^6 + 2*A*M*P^2*a^2*r^3 + 4*A*M*P^2*r^5 - 2*A*M*r^7 - A*P^4*a^2*r^2 + 3*A*P^2*a^2*r^4 + 3*A*P^2*r^6 - A*r^8 + M^4*P^3*b*r^2 - M^4*P*b*r^4 + 4*M^3*P^3*b*r^3 - 4*M^3*P*b*r^5 - M^2*P^5*a^2*b + 2*M^2*P^3*b*r^4 + M^2*P*a^2*b*r^4 - 2*M^2*P*b*r^6 - 4*M*P^3*a^2*b*r^3 - 4*M*P^3*b*r^5 + 4*M*P*a^2*b*r^5 + 4*M*P*b*r^7 + P^5*a^4*b + P^5*a^2*b*r^2 - P^3*a^4*b*r^2 - 4*P^3*a^2*b*r^4 - 3*P^3*b*r^6 + 3*P*a^2*b*r^6 + 3*P*b*r^8)) / (N * D * H)) :
    -2 * a * M * ((ry * X + (r + M) * (Q * A)) * (N * s / r ^ 2) - (r + M) * X * (4 * r * s * ry - a ^ 2 * (Q * A))) / (N * s / r ^ 2) ^ 2 = D / N * Ty := by
  rw [← hs] at hr1
  rw [h, hr1, hX]; field_simp; subst hs hN hD hH; ring1

theorem ThetaS_kerr {y Q P r M a A b N D H Ly Lz Ty Tz Ey Ez : ℝ} (hr : r ≠ 0) (hQ : Q ≠ 0) (hN0 : N ≠ 0) (hD0 : D ≠ 0) (hH0 : H ≠ 0)
    (hy : y = (r^2 + (a^2 - M^2)) * (r^2 - P^2) / (r^2 * Q^2))
    (hN : N = -M^2*r^2 + P^2*a^2 + r^4) (hD : D = P^2*a^2 + r^2*(M + r)^2) (hH : H = P^2*(-M^2 + a^2) + r^4)
    (hLy : Ly = (-M*Q*r^3*(-A*M^2*r^4 + 2*A*M*P^2*a^2*r - 2*A*M*r^5 + 3*A*P^2*a^2*r^2 - A*r^6 - M^4*P*b*r^2 - 2*M^3*P*b*r^3 + M^2*P^3*a^2*b + M^2*P*a^2*b*r^2 - 2*M*P^3*a^2*b*r + 4*M*P*a^2*b*r^3 + 2*M*P*b*r^5 - P^3*a^4*b - 3*P^3*a^2*b*r^2 + 3*P*a^2*b*r^4 + P*b*r^6)) / (N * D * H))
    (hLz : Lz = (2*M*r^2*(-A*M^4*P*r^3 - 2*A*M^3*P*r^4 + A*M^2*P^3*a^2*r + A*M^2*P*a^2*r^3 - 2*A*M*P^3*a^2*r^2 + 4*A*M*P*a^2*r^4 + 2*A*M*P*r^6 - A*P^3*a^4*r - 3*A*P^3*a^2*r^3 + 3*A*P*a^2*r^5 + A*P*r^7 + M^4*P^2*b*r^3 - M^4*b*r^5 - 2*M^3*P^4*a^2*b + 2*M^3*P^2*a^2*b*r^2 + 2*M^3*P^2*b*r^4 - 2*M^3*b*r^6 - 3*M^2*P^4*a^2*b*r + 2*M^2*P^2*a^2*b*r^3 + M^2*a^2*b*r^5 + 2*M*P^4*a^4*b + 2*M*P^4*a^2*b*r^2 - 2*M*P^2*a^4*b*r^2 - 4*M*P^2*a^2*b*r^4 - 2*M*P^2*b*r^6 + 2*M*a^2*b*r^6 + 2*M*b*r^8 + 3*P^4*a^4*b*r + 3*P^4*a^2*b*r^3 - 3*P^2*a^4*b*r^3 - 4*P^2*a^2*b*r^5 - P^2*b*r^7 + a^2*b*r^7 + b*r^9)) / (N * D * H))
    (hTy : Ty = (-M*Q*a*r*(-2*A*M^3*P^2*r^3 - A*M^2*P^2*r^4 - A*M^2*r^6 + 2*A*M*P^2*a^2*r^3 + 4*A*M*P^2*r^5 - 2*A*M*r^7 - A*P^4*a^2*r^2 + 3*A*P^2*a^2*r^4 + 3*A*P^2*r^6 - A*r^8 + M^4*P^3*b*r^2 - M^4*P*b*r^4 + 4*M^3*P^3*b*r^3 - 4*M^3*P*b*r^5 - M^2*P^5*a^2*b + 2*M^2*P^3*b*r^4 + M^2*P*a^2*b*r^4 - 2*M^2*P*b*r^6 - 4*M*P^3*a^2*b*r^3 - 4*M*P^3*b*r^5 + 4*M*P*a^2*b*r^5 + 4*M*P*b*r^7 + P^5*a^4*b + P^5*a^2*b*r^2 - P^3*a^4*b*r^2 - 4*P^3*a^2*b*r^4 - 3*P^3*b*r^6 + 3*P*a^2*b*r^6 + 3*P*b*r^8)) / (N * D * H))
    (hTz : Tz = (2*M*Q^2*a*r^3*(A*M^2*P*r^2 + 4*A*M*P*r^3 - A*P^3*a^2 + 3*A*P*r^4 + 2*M^3*P^2*b*r + M^2*P^2*b*r^2 + M^2*b*r^4 - 2*M*P^2*a^2*b*r - 4*M*P^2*b*r^3 + 2*M*b*r^5 + P^4*a^2*b - 3*P^2*a^2*b*r^2 - 3*P^2*b*r^4 + b*r^6)) / (N * D * H))
    (hEy : Ey = (-M^2*Q*r^4*(-A*M^2*P^2 + A*P^2*a^2 + 2*A*P^2*r^2 - A*r^4 + 2*M^2*P^3*b - 2*M^2*P*b*r^2 - 2*P^3*a^2*b - 2*P^3*b*r^2 + 2*P*a^2*b*r^2 + 2*P*b*r^4)) / (N * H^2))
    (hEz : Ez = (2*M^2*r^2*(-P + r)*(P + r)*(-M^2 + a^2 + r^2)*(2*A*P*r^2 + M^2*P^2*b - P^2*a^2*b - 2*P^2*b*r^2 + b*r^4)) / (N * H^2)) :
    (y * Tz ^ 2 - 4 * Ty ^ 2) / (2 * Q) - Q * (Lz ^ 2 - 4 * y * Ly ^ 2) / 2 + (Ez * (Q * b) - 2 * Ey * A) = 0 ∧
    2 * y * Ty * Tz / Q - 2 * y * Q * Ly * Lz + (A * Ez + 2 * y * (Q * b) * Ey) = 0 := by
  subst hLy hLz hTy hTz hEy hEz hy
  constructor
  · field_simp
    subst hN hD hH; ring1
  · field_simp
    subst hN hD hH; ring1

/-- The two quadrature equations for the Weyl functions of Kerr composed with a conformal map. -/
theorem ThetaS_ext_alg {y Q P r M a A B Qzz Pzz Qy Qyy Py ry rz N D H G Pzy Qzy : ℝ} (hy0 : 0 < y) (hr : 0 < r)
    (hQ : 0 < Q) (hA : 0 < A) (hs0 : 0 < r ^ 2 + (a ^ 2 - M ^ 2))
    (hX : y * Q ^ 2 * r ^ 2 = (r ^ 2 + (a ^ 2 - M ^ 2)) * (r ^ 2 - P ^ 2)) (hN0 : 0 < N) (hD0 : 0 < D) (hH0 : 0 < H)
    (eN : N = r ^ 4 - M ^ 2 * r ^ 2 + a ^ 2 * P ^ 2) (eD : D = r ^ 2 * (r + M) ^ 2 + a ^ 2 * P ^ 2)
    (eH : H = r ^ 4 + (a ^ 2 - M ^ 2) * P ^ 2) (eG : G = (r ^ 2 + (a ^ 2 - M ^ 2)) ^ 2 - a ^ 2 * y * Q ^ 2)
    (hry : ry = r / (2 * H) * (r ^ 2 * (Q ^ 2 + 2 * y * Q * Qy) + 2 * P * (r ^ 2 + (a ^ 2 - M ^ 2)) * Py))
    (hrz : rz = r / (2 * H) * (r ^ 2 * (2 * y * Q * B) + 2 * P * (r ^ 2 + (a ^ 2 - M ^ 2)) * A))
    (c1 : Py = -B / 2) (c2 : Q + 2 * y * Qy = A) (c3 : 2 * Pzy = -Qzz) (c4 : B + 2 * y * Qzy = Pzz)
    (c5 : 6 * Qy + 4 * y * Qyy = -Qzz) {F Fy Fz al ay az E Ey Ez : ℝ}
    (vF : F = N / D) (va : al = -2 * a * M * (r + M) * Q ^ 2 / G) (vE : E = N / H * (A ^ 2 + y * B ^ 2))
    (eFy : Fy = (((4 * r ^ 3 - 2 * M ^ 2 * r) * ry + 2 * a ^ 2 * P * Py) * D
      - N * ((2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * ry + 2 * a ^ 2 * P * Py)) / D ^ 2)
    (eFz : Fz = (((4 * r ^ 3 - 2 * M ^ 2 * r) * rz + 2 * a ^ 2 * P * A) * D
      - N * ((2 * r * (r + M) ^ 2 + 2 * r ^ 2 * (r + M)) * rz + 2 * a ^ 2 * P * A)) / D ^ 2)
    (eay : ay = -2 * a * M * ((ry * Q ^ 2 + (r + M) * (2 * Q * Qy)) * G
      - (r + M) * Q ^ 2 * (4 * r * (r ^ 2 + (a ^ 2 - M ^ 2)) * ry - a ^ 2 * (Q ^ 2 + 2 * y * Q * Qy))) / G ^ 2)
    (eaz : az = -2 * a * M * ((rz * Q ^ 2 + (r + M) * (2 * Q * B)) * G
      - (r + M) * Q ^ 2 * (4 * r * (r ^ 2 + (a ^ 2 - M ^ 2)) * rz - a ^ 2 * (2 * y * Q * B))) / G ^ 2)
    (eEy : Ey = (((4 * r ^ 3 - 2 * M ^ 2 * r) * ry + 2 * a ^ 2 * P * Py) * H
      - N * (4 * r ^ 3 * ry + 2 * (a ^ 2 - M ^ 2) * P * Py)) / H ^ 2 * (A ^ 2 + y * B ^ 2)
      + N / H * (2 * A * Pzy + B ^ 2 + 2 * y * B * Qzy))
    (eEz : Ez = (((4 * r ^ 3 - 2 * M ^ 2 * r) * rz + 2 * a ^ 2 * P * A) * H
      - N * (4 * r ^ 3 * rz + 2 * (a ^ 2 - M ^ 2) * P * A)) / H ^ 2 * (A ^ 2 + y * B ^ 2)
      + N / H * (2 * A * Pzz + 2 * y * B * Qzz)) :
    F ^ 2 * (y * az ^ 2 - 4 * (al + y * ay) ^ 2) / (2 * Q) - 2 * Q * (Fz ^ 2 - 4 * y * Fy ^ 2) / (4 * F ^ 2)
      + (Ez * B - 2 * Ey * (Q + 2 * y * Qy)) / E + (6 * Qy + 4 * y * Qyy - Qzz) = 0 ∧
    2 * y * F ^ 2 * (al + y * ay) * az / Q - 2 * y * Q * Fy * Fz / F ^ 2
      + ((Q + 2 * y * Qy) * Ez + 2 * y * B * Ey) / E - 2 * (B + 2 * y * Qzy) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = Q * b := ⟨B / Q, by field_simp⟩
  have hN' : N = -M^2*r^2 + P^2*a^2 + r^4 := by rw [eN]; ring
  have hD' : D = P^2*a^2 + r^2*(M + r)^2 := by rw [eD]; ring
  have hH' : H = P^2*(-M^2 + a^2) + r^4 := by rw [eH]; ring
  have hy : y = (r^2 + (a^2 - M^2)) * (r^2 - P^2) / (r^2 * Q^2) := by
    field_simp; linear_combination hX
  have eX : y * Q ^ 2 = (r ^ 2 + (a ^ 2 - M ^ 2)) * (r ^ 2 - P ^ 2) / r ^ 2 := by
    field_simp; linear_combination hX
  have hc1 : Py = -(Q * b) / 2 := c1
  have hQA : Q ^ 2 + 2 * y * Q * Qy = Q * A := by rw [← c2]; ring
  have ery : ry = r * Q * (r ^ 2 * A - P * (r ^ 2 + (a ^ 2 - M ^ 2)) * b) / (2 * H) := by
    rw [hry, hQA, hc1]; ring
  have erz : rz = r * (r ^ 2 + (a ^ 2 - M ^ 2)) * ((r ^ 2 - P ^ 2) * b + P * A) / H := by
    rw [hrz, show r ^ 2 * (2 * y * Q * (Q * b)) = 2 * b * (y * Q ^ 2 * r ^ 2) by ring, hX]; ring
  have eG' : G = N * (r ^ 2 + (a ^ 2 - M ^ 2)) / r ^ 2 := by
    rw [eG, eN]; field_simp; linear_combination (-a ^ 2) * hX
  have eQy : y * Qy = (A - Q) / 2 := by linarith
  obtain ⟨Ly, hLy⟩ : ∃ x, x = (-M*Q*r^3*(-A*M^2*r^4 + 2*A*M*P^2*a^2*r - 2*A*M*r^5 + 3*A*P^2*a^2*r^2 - A*r^6 - M^4*P*b*r^2 - 2*M^3*P*b*r^3 + M^2*P^3*a^2*b + M^2*P*a^2*b*r^2 - 2*M*P^3*a^2*b*r + 4*M*P*a^2*b*r^3 + 2*M*P*b*r^5 - P^3*a^4*b - 3*P^3*a^2*b*r^2 + 3*P*a^2*b*r^4 + P*b*r^6)) / (N * D * H) := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ x, x = (2*M*r^2*(-A*M^4*P*r^3 - 2*A*M^3*P*r^4 + A*M^2*P^3*a^2*r + A*M^2*P*a^2*r^3 - 2*A*M*P^3*a^2*r^2 + 4*A*M*P*a^2*r^4 + 2*A*M*P*r^6 - A*P^3*a^4*r - 3*A*P^3*a^2*r^3 + 3*A*P*a^2*r^5 + A*P*r^7 + M^4*P^2*b*r^3 - M^4*b*r^5 - 2*M^3*P^4*a^2*b + 2*M^3*P^2*a^2*b*r^2 + 2*M^3*P^2*b*r^4 - 2*M^3*b*r^6 - 3*M^2*P^4*a^2*b*r + 2*M^2*P^2*a^2*b*r^3 + M^2*a^2*b*r^5 + 2*M*P^4*a^4*b + 2*M*P^4*a^2*b*r^2 - 2*M*P^2*a^4*b*r^2 - 4*M*P^2*a^2*b*r^4 - 2*M*P^2*b*r^6 + 2*M*a^2*b*r^6 + 2*M*b*r^8 + 3*P^4*a^4*b*r + 3*P^4*a^2*b*r^3 - 3*P^2*a^4*b*r^3 - 4*P^2*a^2*b*r^5 - P^2*b*r^7 + a^2*b*r^7 + b*r^9)) / (N * D * H) := ⟨_, rfl⟩
  obtain ⟨Ty, hTy⟩ : ∃ x, x = (-M*Q*a*r*(-2*A*M^3*P^2*r^3 - A*M^2*P^2*r^4 - A*M^2*r^6 + 2*A*M*P^2*a^2*r^3 + 4*A*M*P^2*r^5 - 2*A*M*r^7 - A*P^4*a^2*r^2 + 3*A*P^2*a^2*r^4 + 3*A*P^2*r^6 - A*r^8 + M^4*P^3*b*r^2 - M^4*P*b*r^4 + 4*M^3*P^3*b*r^3 - 4*M^3*P*b*r^5 - M^2*P^5*a^2*b + 2*M^2*P^3*b*r^4 + M^2*P*a^2*b*r^4 - 2*M^2*P*b*r^6 - 4*M*P^3*a^2*b*r^3 - 4*M*P^3*b*r^5 + 4*M*P*a^2*b*r^5 + 4*M*P*b*r^7 + P^5*a^4*b + P^5*a^2*b*r^2 - P^3*a^4*b*r^2 - 4*P^3*a^2*b*r^4 - 3*P^3*b*r^6 + 3*P*a^2*b*r^6 + 3*P*b*r^8)) / (N * D * H) := ⟨_, rfl⟩
  obtain ⟨Tz, hTz⟩ : ∃ x, x = (2*M*Q^2*a*r^3*(A*M^2*P*r^2 + 4*A*M*P*r^3 - A*P^3*a^2 + 3*A*P*r^4 + 2*M^3*P^2*b*r + M^2*P^2*b*r^2 + M^2*b*r^4 - 2*M*P^2*a^2*b*r - 4*M*P^2*b*r^3 + 2*M*b*r^5 + P^4*a^2*b - 3*P^2*a^2*b*r^2 - 3*P^2*b*r^4 + b*r^6)) / (N * D * H) := ⟨_, rfl⟩
  obtain ⟨Ey_, hEy⟩ : ∃ x, x = (-M^2*Q*r^4*(-A*M^2*P^2 + A*P^2*a^2 + 2*A*P^2*r^2 - A*r^4 + 2*M^2*P^3*b - 2*M^2*P*b*r^2 - 2*P^3*a^2*b - 2*P^3*b*r^2 + 2*P*a^2*b*r^2 + 2*P*b*r^4)) / (N * H^2) := ⟨_, rfl⟩
  obtain ⟨Ez_, hEz⟩ : ∃ x, x = (2*M^2*r^2*(-P + r)*(P + r)*(-M^2 + a^2 + r^2)*(2*A*P*r^2 + M^2*P^2*b - P^2*a^2*b - 2*P^2*b*r^2 + b*r^4)) / (N * H^2) := ⟨_, rfl⟩
  obtain ⟨k1, k2⟩ := ThetaS_kerr (A := A) (b := b) hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hy hN' hD' hH' hLy hLz hTy hTz hEy hEz
  have fy : Fy = F * Ly := by
    rw [eFy, vF, hc1]; exact ThetaS_Fy hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hN' hD' hH' ery hLy
  have fz : Fz = F * Lz := by
    rw [eFz, vF]; exact ThetaS_Fz hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hN' hD' hH' erz hLz
  have ey := ThetaS_Ey hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hN' hD' hH' ery hEy
  have ez := ThetaS_Ez hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hN' hD' hH' erz hEz
  have tz : az = F⁻¹ * Tz := by
    have := ThetaS_Tz hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hs0.ne' rfl eX hN' hD' hH' erz hTz
    rw [vF, inv_div, ← this, eaz, eG']; ring
  have ty : al + y * ay = F⁻¹ * Ty := by
    have := ThetaS_Ty hr.ne' hQ.ne' hN0.ne' hD0.ne' hH0.ne' hs0.ne' rfl eX hN' hD' hH' ery hTy
    rw [vF, inv_div, ← this, ← eG', va, eay]
    have hG0 : G ≠ 0 := by rw [eG']; positivity
    rw [← hQA]; field_simp; ring
  have hF : 0 < F := by rw [vF]; positivity
  have hE : 0 < N / H := by positivity
  rw [hc1, ey] at eEy
  rw [ez] at eEz
  rw [eEy, eEz, vE, fy, fz, tz, ty, c2, show Pzy = -Qzz / 2 by linarith, show 2 * y * (Q * b) * Qzy = (Q * b) * (Pzz - Q * b) by
    linear_combination (Q * b) * c4, show 6 * Qy + 4 * y * Qyy = -Qzz from c5, show Q * b + 2 * y * Qzy = Pzz from c4]
  have hW : 0 < A ^ 2 + y * (Q * b) ^ 2 := by positivity
  clear * - k1 k2 hW hE hF hQ
  generalize N / H = E at *
  constructor
  · obtain ⟨G, eG⟩ : ∃ G, G = A ^ 2 + y * (Q * b) ^ 2 := ⟨_, rfl⟩
    rw [← eG] at hW ⊢
    have e : ((E * Ez_ * G + E * (2 * A * Pzz + 2 * y * (Q * b) * Qzz)) * (Q * b)
        - 2 * (E * Ey_ * G + E * (2 * A * (-Qzz / 2) + (Q * b) ^ 2 + (Q * b) * (Pzz - Q * b))) * A) / (E * G)
        = Ez_ * (Q * b) - 2 * Ey_ * A + 2 * Qzz := by
      field_simp; rw [eG]; ring
    rw [e]
    linear_combination (norm := (field_simp; ring1)) k1
  · obtain ⟨G, eG⟩ : ∃ G, G = A ^ 2 + y * (Q * b) ^ 2 := ⟨_, rfl⟩
    rw [← eG] at hW ⊢
    have e : (A * (E * Ez_ * G + E * (2 * A * Pzz + 2 * y * (Q * b) * Qzz))
        + 2 * y * (Q * b) * (E * Ey_ * G + E * (2 * A * (-Qzz / 2) + (Q * b) ^ 2 + (Q * b) * (Pzz - Q * b)))) / (E * G)
        = A * Ez_ + 2 * y * (Q * b) * Ey_ + 2 * Pzz := by
      field_simp; rw [eG]; ring
    rw [e]
    linear_combination (norm := (field_simp; ring1)) k2

end KerrPerfectFluid
