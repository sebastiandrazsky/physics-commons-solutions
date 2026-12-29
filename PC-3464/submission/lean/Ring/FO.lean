import Ring.Sol
/-! First-order relations in matrix form, derived from the normalized identities. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
theorem canc {U U' z : Sm Ω} (h : U * U' = 1) (h2 : U * z = 0) : z = 0 := by linear_combination U' * h2 - z * h
theorem dk_num (i) (n : ℕ) [n.AtLeastTwo] : dk hΩ i (OfNat.ofNat n) = 0 := (dk hΩ i).map_natCast n
macro "nrm" "[" S:ident "]" "at" h:ident : tactic =>
  `(tactic| simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, Sol.s0 $S, Sol.s1 $S, Sol.gu0 $S, Sol.guv $S, Sol.gu10 $S,
    Sol.gu1v $S, Sol.gv0 $S, Sol.gvu $S, Sol.gv10 $S, Sol.gv1u $S] at $h:ident)
namespace Sol
variable (S : Sol hΩ)
theorem hs2 : S.s ^ 2 * S.si ^ 2 = 1 := by linear_combination (S.s * S.si + 1) * S.hs
theorem uX2 : (S.gu * S.gv * S.X ^ 2) * (S.gui * S.gvi * S.Xi ^ 2) = 1 := by
  linear_combination (S.gu * S.gui * S.gv * S.gvi * (S.X * S.Xi + 1)) * S.hX + (S.gv * S.gvi) * S.hgu + S.hgv
theorem uX2s : (S.gu * S.gv * S.X ^ 2 * S.s ^ 2) * (S.gui * S.gvi * S.Xi ^ 2 * S.si ^ 2) = 1 := by
  linear_combination S.uX2 * S.s ^ 2 * S.si ^ 2 + (S.s * S.si + 1) * S.hs
theorem ss : S.si ^ 2 * S.s ^ 2 = 1 := by linear_combination (S.s * S.si + 1) * S.hs
/-! algebraic relations -/
theorem i01 : S.G00 * S.k01 + S.G01 * S.k11 + S.G02 * S.k12 - S.A0 * S.r1 = 0 := canc S.uX2 (by linear_combination S.e_inv01)
theorem i02 : S.G00 * S.k02 + S.G01 * S.k12 + S.G02 * S.k22 - S.A0 * S.r2 = 0 := canc S.uX2 (by linear_combination S.e_inv02)
theorem i00 : S.G00 * S.k00 - S.A0 * S.r0 + S.s ^ 2 * (S.G01 * S.k01 + S.G02 * S.k02) - 1 = 0 := canc S.uX2 (by linear_combination S.e_inv00)
theorem i11 : S.s ^ 2 * (S.G01 * S.k01 - S.A1 * S.r1 + S.G11 * S.k11 + S.G12 * S.k12) - 1 = 0 := canc S.uX2 (by linear_combination S.e_inv11)
theorem i12 : S.G01 * S.k02 - S.A1 * S.r2 + S.G11 * S.k12 + S.G12 * S.k22 = 0 := canc S.uX2s (by linear_combination S.e_inv12)
theorem i10 : S.G01 * S.k00 - S.A1 * S.r0 + S.s ^ 2 * (S.G11 * S.k01 + S.G12 * S.k02) = 0 := canc S.uX2 (by linear_combination S.e_inv10)
theorem i21 : S.G02 * S.k01 - S.A2 * S.r1 + S.G12 * S.k11 + S.G22 * S.k12 = 0 := canc S.uX2s (by linear_combination S.e_inv21)
theorem i22 : S.s ^ 2 * (S.G02 * S.k02 - S.A2 * S.r2 + S.G12 * S.k12 + S.G22 * S.k22) - 1 = 0 := canc S.uX2 (by linear_combination S.e_inv22)
theorem i20 : S.G02 * S.k00 - S.A2 * S.r0 + S.s ^ 2 * (S.G12 * S.k01 + S.G22 * S.k02) = 0 := canc S.uX2 (by linear_combination S.e_inv20)
theorem j1 : S.k01 * S.A0 + S.k11 * S.A1 + S.k12 * S.A2 - S.r1 = 0 := canc S.uX2 (by linear_combination S.e_r1)
theorem j2 : S.k02 * S.A0 + S.k12 * S.A1 + S.k22 * S.A2 - S.r2 = 0 := canc S.uX2 (by linear_combination S.e_r2)
theorem j0 : S.k00 * S.A0 + S.s ^ 2 * (S.k01 * S.A1 + S.k02 * S.A2) - S.r0 = 0 := canc S.uX2 (by linear_combination S.e_r0)
theorem d0 : S.gu * S.gv * (S.k11 * S.k22 - S.k12 ^ 2) - (S.G00 - S.A0 ^ 2) = 0 := canc S.uX2 (by linear_combination S.e_adj0)
theorem d1 : S.gu * S.gv * (S.k12 * S.k02 - S.k01 * S.k22) - (S.G01 - S.A0 * S.A1) = 0 := canc S.uX2 (by linear_combination S.e_adj1)
theorem d2 : S.gu * S.gv * (S.k01 * S.k12 - S.k02 * S.k11) - (S.G02 - S.A0 * S.A2) = 0 := canc S.uX2 (by linear_combination S.e_adj2)
end Sol
/-- cancels the unit `g X²` -/
theorem uu {g gi X Xi : Sm Ω} (h : g * gi = 1) (h' : X * Xi = 1) : (g * X ^ 2) * (gi * Xi ^ 2) = 1 := by
  linear_combination (g * gi * (X * Xi + 1)) * h' + h
theorem uus {g gi X Xi s si : Sm Ω} (h : g * gi = 1) (h' : X * Xi = 1) (hs : s * si = 1) : (g * X ^ 2 * s) * (gi * Xi ^ 2 * si) = 1 := by
  linear_combination (uu h h') * s * si + hs
namespace Sol
variable (S : Sol hΩ)
theorem m1v : dk hΩ 1 S.B1 - (S.A2 * dk hΩ 1 S.A0 - S.A0 * dk hΩ 1 S.A2) - S.gu * (S.k01 * dk hΩ 0 S.A0 + S.k11 * dk hΩ 0 S.A1 + S.k12 * dk hΩ 0 S.A2) = 0 := by
  have h := S.e_max1v
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 0 S.X * S.j1)
theorem m2v : dk hΩ 1 S.B2 - (S.A0 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.A0) - S.gu * (S.k02 * dk hΩ 0 S.A0 + S.k12 * dk hΩ 0 S.A1 + S.k22 * dk hΩ 0 S.A2) = 0 := by
  have h := S.e_max2v
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 0 S.X * S.j2)
theorem m0v : S.s ^ 2 * (dk hΩ 1 S.B0 - (S.A1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.A1)) - S.gu * (S.k00 * dk hΩ 0 S.A0 + S.s ^ 2 * (S.k01 * dk hΩ 0 S.A1 + S.k02 * dk hΩ 0 S.A2)) = 0 := by
  have h := S.e_max0v
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 0 S.X * S.j0)
theorem ytpv' : dk hΩ 1 S.Y01 - (S.B1 * dk hΩ 1 S.A0 - S.A0 * dk hΩ 1 S.B1) - S.gu * (S.G00 * dk hΩ 0 S.k01 + S.G01 * dk hΩ 0 S.k11 + S.G02 * dk hΩ 0 S.k12 - S.A0 * dk hΩ 0 S.r1) = 0 := by
  have h := S.e_ytpv
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i01)
theorem ytsv' : dk hΩ 1 S.Y02 - (S.B2 * dk hΩ 1 S.A0 - S.A0 * dk hΩ 1 S.B2) - S.gu * (S.G00 * dk hΩ 0 S.k02 + S.G01 * dk hΩ 0 S.k12 + S.G02 * dk hΩ 0 S.k22 - S.A0 * dk hΩ 0 S.r2) = 0 := by
  have h := S.e_ytsv
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i02)
theorem ypsv' : dk hΩ 1 S.Y12 - (S.B2 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B2) - S.gu * (S.G01 * dk hΩ 0 S.k02 + S.G11 * dk hΩ 0 S.k12 + S.G12 * dk hΩ 0 S.k22 - S.A1 * dk hΩ 0 S.r2) = 0 := by
  have h := S.e_ypsv
  nrm [S] at h
  exact canc (uus S.hgv S.hX S.hs2) (by linear_combination h + S.s ^ 2 * (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i12)
theorem yspv' : dk hΩ 1 S.Y21 - (S.B1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.B1) - S.gu * (S.G02 * dk hΩ 0 S.k01 + S.G12 * dk hΩ 0 S.k11 + S.G22 * dk hΩ 0 S.k12 - S.A2 * dk hΩ 0 S.r1) = 0 := by
  have h := S.e_yspv
  nrm [S] at h
  exact canc (uus S.hgv S.hX S.hs2) (by linear_combination h + S.s ^ 2 * (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i21)
theorem yd1v' : dk hΩ 1 S.Yd1 - ((S.B1 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B1) - (S.B2 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.B2)) - S.gu * ((S.G01 * dk hΩ 0 S.k01 + S.G11 * dk hΩ 0 S.k11 + S.G12 * dk hΩ 0 S.k12 - S.A1 * dk hΩ 0 S.r1) - (S.G02 * dk hΩ 0 S.k02 + S.G12 * dk hΩ 0 S.k12 + S.G22 * dk hΩ 0 S.k22 - S.A2 * dk hΩ 0 S.r2)) = 0 := by
  have h := S.e_yd1v
  nrm [S] at h
  exact canc (uus S.hgv S.hX S.hs2) (by linear_combination h + (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * (S.i11 - S.i22))
theorem yptv' : S.s ^ 2 * (dk hΩ 1 S.Y10 - (S.B0 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B0)) - S.gu * (S.G01 * dk hΩ 0 S.k00 + S.G11 * (S.s ^ 2 * dk hΩ 0 S.k01 + 2 * 1 * S.s * S.k01) + S.G12 * (S.s ^ 2 * dk hΩ 0 S.k02 + 2 * 1 * S.s * S.k02) - S.A1 * dk hΩ 0 S.r0) = 0 := by
  have h := S.e_yptv
  nrm [S] at h
  exact canc (uus S.hgv S.hX S.hs) (by linear_combination h + S.s * (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i10)
theorem ystv' : S.s ^ 2 * (dk hΩ 1 S.Y20 - (S.B0 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.B0)) - S.gu * (S.G02 * dk hΩ 0 S.k00 + S.G12 * (S.s ^ 2 * dk hΩ 0 S.k01 + 2 * 1 * S.s * S.k01) + S.G22 * (S.s ^ 2 * dk hΩ 0 S.k02 + 2 * 1 * S.s * S.k02) - S.A2 * dk hΩ 0 S.r0) = 0 := by
  have h := S.e_ystv
  nrm [S] at h
  exact canc (uus S.hgv S.hX S.hs) (by linear_combination h + S.s * (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * S.i20)
theorem yd2v' : S.s ^ 3 * (dk hΩ 1 S.Yd2 - ((S.B0 * dk hΩ 1 S.A0 - S.A0 * dk hΩ 1 S.B0) - (S.B1 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B1))) - S.gu * (S.s * (S.G00 * dk hΩ 0 S.k00 + S.G01 * (S.s ^ 2 * dk hΩ 0 S.k01 + 2 * 1 * S.s * S.k01) + S.G02 * (S.s ^ 2 * dk hΩ 0 S.k02 + 2 * 1 * S.s * S.k02) - S.A0 * dk hΩ 0 S.r0) - S.s ^ 3 * (S.G01 * dk hΩ 0 S.k01 + S.G11 * dk hΩ 0 S.k11 + S.G12 * dk hΩ 0 S.k12 - S.A1 * dk hΩ 0 S.r1) - 2 * 1) = 0 := by
  have h := S.e_yd2v
  nrm [S] at h
  exact canc (uu S.hgv S.hX) (by linear_combination h + S.s * (S.X * (S.gu1 * S.gv * S.X + S.gu * S.gv * dk hΩ 0 S.X)) * (S.i00 - S.i11))
theorem m1u : dk hΩ 0 S.B1 - (S.A2 * dk hΩ 0 S.A0 - S.A0 * dk hΩ 0 S.A2) - S.gv * (S.k01 * dk hΩ 1 S.A0 + S.k11 * dk hΩ 1 S.A1 + S.k12 * dk hΩ 1 S.A2) = 0 := by
  have h := S.e_max1u
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 1 S.X * S.j1)
theorem m2u : dk hΩ 0 S.B2 - (S.A0 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.A0) - S.gv * (S.k02 * dk hΩ 1 S.A0 + S.k12 * dk hΩ 1 S.A1 + S.k22 * dk hΩ 1 S.A2) = 0 := by
  have h := S.e_max2u
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 1 S.X * S.j2)
theorem m0u : S.s ^ 2 * (dk hΩ 0 S.B0 - (S.A1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.A1)) - S.gv * (S.k00 * dk hΩ 1 S.A0 + S.s ^ 2 * (S.k01 * dk hΩ 1 S.A1 + S.k02 * dk hΩ 1 S.A2)) = 0 := by
  have h := S.e_max0u
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + S.gu * S.gv * S.X * dk hΩ 1 S.X * S.j0)
theorem ytpu' : dk hΩ 0 S.Y01 - (S.B1 * dk hΩ 0 S.A0 - S.A0 * dk hΩ 0 S.B1) - S.gv * (S.G00 * dk hΩ 1 S.k01 + S.G01 * dk hΩ 1 S.k11 + S.G02 * dk hΩ 1 S.k12 - S.A0 * dk hΩ 1 S.r1) = 0 := by
  have h := S.e_ytpu
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i01)
theorem ytsu' : dk hΩ 0 S.Y02 - (S.B2 * dk hΩ 0 S.A0 - S.A0 * dk hΩ 0 S.B2) - S.gv * (S.G00 * dk hΩ 1 S.k02 + S.G01 * dk hΩ 1 S.k12 + S.G02 * dk hΩ 1 S.k22 - S.A0 * dk hΩ 1 S.r2) = 0 := by
  have h := S.e_ytsu
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i02)
theorem ypsu' : dk hΩ 0 S.Y12 - (S.B2 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B2) - S.gv * (S.G01 * dk hΩ 1 S.k02 + S.G11 * dk hΩ 1 S.k12 + S.G12 * dk hΩ 1 S.k22 - S.A1 * dk hΩ 1 S.r2) = 0 := by
  have h := S.e_ypsu
  nrm [S] at h
  exact canc (uus S.hgu S.hX S.hs2) (by linear_combination h + S.s ^ 2 * (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i12)
theorem yspu' : dk hΩ 0 S.Y21 - (S.B1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.B1) - S.gv * (S.G02 * dk hΩ 1 S.k01 + S.G12 * dk hΩ 1 S.k11 + S.G22 * dk hΩ 1 S.k12 - S.A2 * dk hΩ 1 S.r1) = 0 := by
  have h := S.e_yspu
  nrm [S] at h
  exact canc (uus S.hgu S.hX S.hs2) (by linear_combination h + S.s ^ 2 * (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i21)
theorem yd1u' : dk hΩ 0 S.Yd1 - ((S.B1 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B1) - (S.B2 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.B2)) - S.gv * ((S.G01 * dk hΩ 1 S.k01 + S.G11 * dk hΩ 1 S.k11 + S.G12 * dk hΩ 1 S.k12 - S.A1 * dk hΩ 1 S.r1) - (S.G02 * dk hΩ 1 S.k02 + S.G12 * dk hΩ 1 S.k12 + S.G22 * dk hΩ 1 S.k22 - S.A2 * dk hΩ 1 S.r2)) = 0 := by
  have h := S.e_yd1u
  nrm [S] at h
  exact canc (uus S.hgu S.hX S.hs2) (by linear_combination h + (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * (S.i11 - S.i22))
theorem yptu' : S.s ^ 2 * (dk hΩ 0 S.Y10 - (S.B0 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B0)) - S.gv * (S.G01 * dk hΩ 1 S.k00 + S.G11 * (S.s ^ 2 * dk hΩ 1 S.k01 + 2 * (-1) * S.s * S.k01) + S.G12 * (S.s ^ 2 * dk hΩ 1 S.k02 + 2 * (-1) * S.s * S.k02) - S.A1 * dk hΩ 1 S.r0) = 0 := by
  have h := S.e_yptu
  nrm [S] at h
  exact canc (uus S.hgu S.hX S.hs) (by linear_combination h + S.s * (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i10)
theorem ystu' : S.s ^ 2 * (dk hΩ 0 S.Y20 - (S.B0 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.B0)) - S.gv * (S.G02 * dk hΩ 1 S.k00 + S.G12 * (S.s ^ 2 * dk hΩ 1 S.k01 + 2 * (-1) * S.s * S.k01) + S.G22 * (S.s ^ 2 * dk hΩ 1 S.k02 + 2 * (-1) * S.s * S.k02) - S.A2 * dk hΩ 1 S.r0) = 0 := by
  have h := S.e_ystu
  nrm [S] at h
  exact canc (uus S.hgu S.hX S.hs) (by linear_combination h + S.s * (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * S.i20)
theorem yd2u' : S.s ^ 3 * (dk hΩ 0 S.Yd2 - ((S.B0 * dk hΩ 0 S.A0 - S.A0 * dk hΩ 0 S.B0) - (S.B1 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B1))) - S.gv * (S.s * (S.G00 * dk hΩ 1 S.k00 + S.G01 * (S.s ^ 2 * dk hΩ 1 S.k01 + 2 * (-1) * S.s * S.k01) + S.G02 * (S.s ^ 2 * dk hΩ 1 S.k02 + 2 * (-1) * S.s * S.k02) - S.A0 * dk hΩ 1 S.r0) - S.s ^ 3 * (S.G01 * dk hΩ 1 S.k01 + S.G11 * dk hΩ 1 S.k11 + S.G12 * dk hΩ 1 S.k12 - S.A1 * dk hΩ 1 S.r1) - 2 * (-1)) = 0 := by
  have h := S.e_yd2u
  nrm [S] at h
  exact canc (uu S.hgu S.hX) (by linear_combination h + S.s * (S.X * (S.gu * S.gv1 * S.X + S.gu * S.gv * dk hΩ 1 S.X)) * (S.i00 - S.i11))
end Sol
end Sm
end Ring5
