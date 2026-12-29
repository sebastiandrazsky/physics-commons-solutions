import KerrSource.Statement

/-! # The interface between the existence proof and the geometry

Points are `p = (y, z)` with `y = ϖ²`. All fields are globally defined smooth functions on `ℝ × ℝ`; the equations are asked
only for `0 < y`, `y + z² < 1`, the boundary conditions only on `y + z² = 1`, `0 ≤ y`. Mass `M`, spin parameter `a` (any sign). -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

abbrev Pt := ℝ × ℝ

def dy (f : Pt → ℝ) (p : Pt) : ℝ := fderiv ℝ f p (1, 0)
def dz (f : Pt → ℝ) (p : Pt) : ℝ := fderiv ℝ f p (0, 1)
/-- `r ∂_r`. -/
def rad (f : Pt → ℝ) (p : Pt) : ℝ := 2 * p.1 * dy f p + p.2 * dz f p
/-- `∇f · ∇g` in the plane `(ϖ, z)`. -/
def gdot (f g : Pt → ℝ) (p : Pt) : ℝ := 4 * p.1 * dy f p * dy g p + dz f p * dz g p
/-- `Lap_n f = ∂_z² f + ∂_ϖ² f + (n-2) ϖ⁻¹ ∂_ϖ f`. -/
def Lap (n : ℝ) (f : Pt → ℝ) (p : Pt) : ℝ :=
  dz (dz f) p + 4 * p.1 * dy (dy f) p + 2 * (n - 1) * dy f p

/-- `U, k`: potentials; `ω = y α`; `Y = ϖ (1 + β)`; stream function `ψ = y χ`; `f = P + i ϖ Q` the conformal map of the
exterior; `Wt, Wp`: primitives of the laws `w_t(ψ)`, `w_φ(ψ)`. -/
structure Data where
  (M a eps : ℝ) (U α β k χ P Q : Pt → ℝ) (Wt Wp : ℝ → ℝ)

namespace Data

variable (d : Data) (p : Pt)

def F : ℝ := Real.exp (2 * d.U p)
def m : ℝ := Real.exp (2 * d.k p - 2 * d.U p)
def R : ℝ := 1 + d.β p
def ψ : ℝ := p.1 * d.χ p
def om : ℝ := p.1 * d.α p
/-- `Y²`. -/
def Ysq : ℝ := p.1 * d.R p ^ 2
def wt : ℝ := deriv d.Wt (d.ψ p)
def wp : ℝ := deriv d.Wp (d.ψ p)
def wt1 : ℝ := deriv (deriv d.Wt) (d.ψ p)
def wp1 : ℝ := deriv (deriv d.Wp) (d.ψ p)
def v : ℝ := d.wp p + d.om p * d.wt p
def v1 : ℝ := d.wp1 p + d.om p * d.wt1 p
def V : ℝ := d.Wp (d.ψ p) + d.om p * d.Wt (d.ψ p)
/-- `⟨w,w⟩`, `⟨w,W⟩`, `⟨W,W⟩`, `⟨w,w'⟩`. -/
def ww : ℝ := -d.wt p ^ 2 / d.F p + d.F p * d.v p ^ 2 / d.Ysq p
def wW : ℝ := -d.wt p * d.Wt (d.ψ p) / d.F p + d.F p * d.v p * d.V p / d.Ysq p
def WW : ℝ := -d.Wt (d.ψ p) ^ 2 / d.F p + d.F p * d.V p ^ 2 / d.Ysq p
def ww' : ℝ := -d.wt p * d.wt1 p / d.F p + d.F p * d.v p * d.v1 p / d.Ysq p
def Stt : ℝ := 8 * Real.pi * d.wt p ^ 2 - 4 * Real.pi * d.eps * d.F p
  - 128 * Real.pi ^ 2 * d.Wt (d.ψ p) ^ 2 / d.Ysq p
/-- Twice the pressure. -/
def twoP : ℝ := -d.ww p - gdot d.ψ d.ψ p / (d.m p * d.Ysq p) - d.eps

/-! Kerr (mass `M`, spin parameter `a`) in Weyl coordinates, composed with `f = P + i ϖ Q`; `ka = a² - M²`, and `rho = r - M` is the
non-negative root of `rho⁴ - (P² + y Q² - ka) rho² - ka P² = 0`, that is `y Q² rho² = (rho² + ka) (rho² - P²)`. -/

def ka : ℝ := d.a ^ 2 - d.M ^ 2
/-- `P² + y Q² - ka`. -/
def sK : ℝ := d.P p ^ 2 + p.1 * d.Q p ^ 2 - d.ka
def rho : ℝ := Real.sqrt ((d.sK p + Real.sqrt (d.sK p ^ 2 + 4 * d.ka * d.P p ^ 2)) / 2)
/-- `e^{2 U_K}`. -/
def FK : ℝ := (d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2) /
  (d.rho p ^ 2 * (d.rho p + d.M) ^ 2 + d.a ^ 2 * d.P p ^ 2)
/-- `ω_K / y`. -/
def aK : ℝ := -2 * d.a * d.M * (d.rho p + d.M) * d.Q p ^ 2 / ((d.rho p ^ 2 + d.ka) ^ 2 - d.a ^ 2 * p.1 * d.Q p ^ 2)
/-- `e^{2 k_K} |f'|²`. -/
def EK : ℝ := (d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2) / (d.rho p ^ 4 + d.ka * d.P p ^ 2) *
  (dz d.P p ^ 2 + p.1 * dz d.Q p ^ 2)

/-- The list of scalar conditions; `δ` is the half width of the collar on which `f` is holomorphic. -/
structure IsSol (δ : ℝ) : Prop where
  M_pos : 0 < d.M
  a_ne : d.a ≠ 0
  eps_pos : 0 < d.eps
  smU : ContDiff ℝ ∞ d.U
  smα : ContDiff ℝ ∞ d.α
  smβ : ContDiff ℝ ∞ d.β
  smk : ContDiff ℝ ∞ d.k
  smχ : ContDiff ℝ ∞ d.χ
  smP : ContDiff ℝ ∞ d.P
  smQ : ContDiff ℝ ∞ d.Q
  smWt : ContDiff ℝ ∞ d.Wt
  smWp : ContDiff ℝ ∞ d.Wp
  R_pos : ∀ p, 0 < d.R p
  Wt0 : d.Wt 0 = 0
  Wp0 : d.Wp 0 = 0
  wp0 : deriv d.Wp 0 = 0
  eqU : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
    Lap 3 d.U p + gdot d.β d.U p / d.R p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p)
      - d.m p / d.F p * d.Stt p = 0
  eqω : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
    Lap 5 d.α p + 4 * gdot d.α d.U p - gdot d.α d.β p / d.R p + 4 * d.α p * (4 * dy d.U p - dy d.β p / d.R p)
      + 16 * Real.pi * d.m p / (d.F p * p.1) *
        (d.wt p * d.v p - 16 * Real.pi * d.Wt (d.ψ p) * d.V p / d.Ysq p) = 0
  eqY : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
    Lap 4 d.β p + 8 * Real.pi * d.m p * d.R p * (d.ww p + d.eps)
      - 128 * Real.pi ^ 2 * d.m p * d.WW p / (p.1 * d.R p) = 0
  eqk : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
    2 * Lap 2 d.k p - 2 * d.m p / d.F p * d.Stt p + d.F p ^ 2 * gdot d.om d.om p / (2 * d.Ysq p)
      + 2 * gdot d.U d.U p + 8 * Real.pi * gdot d.ψ d.ψ p / d.Ysq p - 8 * Real.pi * d.m p * d.ww p
      + 384 * Real.pi ^ 2 * d.m p * d.WW p / d.Ysq p = 0
  eqψ : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
    Lap 5 d.χ p - gdot d.χ d.β p / d.R p - 4 * d.χ p * dy d.β p / d.R p
      + d.m p * d.R p ^ 2 * d.ww' p - 16 * Real.pi * d.m p * d.wW p / p.1 = 0
  /-- Cauchy-Riemann equations of `f` on a collar of the unit sphere. -/
  cr1 : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| < δ → 2 * dy d.P p = -dz d.Q p
  cr2 : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| < δ → d.Q p + 2 * p.1 * dy d.Q p = dz d.P p
  bU : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.F p = d.FK p ∧ rad d.F p = rad d.FK p
  bα : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.α p = d.aK p ∧ rad d.α p = rad d.aK p
  bβ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.R p = d.Q p ∧ rad d.R p = rad d.Q p
  bk : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → Real.exp (2 * d.k p) = d.EK p
  bχ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.χ p = 0
  bp : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → d.twoP p = 0
  p_nonneg : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 → 0 ≤ d.twoP p
  wt_neg : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → d.wt p < 0
  rotates : ∃ p : Pt, 0 < p.1 ∧ p.1 + p.2 ^ 2 < 1 ∧ d.wp p ≠ 0

/-- Smallness. Only values and first derivatives of a few functions; no second derivatives. -/
structure Small (δ ε : ℝ) : Prop where
  M_le : d.M ≤ ε
  a_le : |d.a| ≤ ε
  fields : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 →
    |d.U p| ≤ ε ∧ |d.α p| ≤ ε ∧ |d.β p| ≤ ε ∧ |d.k p| ≤ ε ∧ |dy d.β p| ≤ ε ∧ |dy d.k p| ≤ ε
  laws : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 →
    |d.Wt (d.ψ p)| ≤ ε * p.1 ∧ |d.Wp (d.ψ p)| ≤ ε * p.1 ^ 2
  collar : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| ≤ δ →
    |d.P p - p.2| ≤ ε ∧ |d.Q p - 1| ≤ ε ∧ |dy d.P p| ≤ ε ∧ |dz d.P p - 1| ≤ ε ∧ |dy d.Q p| ≤ ε ∧ |dz d.Q p| ≤ ε

end Data

end

end KerrPerfectFluid
