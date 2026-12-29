import KerrSource.Bridge.Scaled

/-! # Power series in two variables, and the core statement

A field is an array `a : ℕ × ℕ → ℝ` of coefficients of `y^i z^j`, `y = ϖ²`, measured in the weighted `ℓ¹` norm
`wn c a = Σ |a (i,j)| c^(i+j)`. For `c > 1` the series is analytic on the open box `|y|, |z| < c`, which contains the closed
half ball `0 ≤ y`, `y + z² ≤ 1`. So smoothness up to and across the surface costs nothing. -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-! ## Two variables -/

abbrev Arr := ℕ × ℕ → ℝ

def WS (c : ℝ) (a : Arr) : Prop := Summable fun q : ℕ × ℕ => |a q| * c ^ (q.1 + q.2)
def wn (c : ℝ) (a : Arr) : ℝ := ∑' q : ℕ × ℕ, |a q| * c ^ (q.1 + q.2)
/-- The function with coefficients `a`. -/
def ev (a : Arr) (p : Pt) : ℝ := ∑' q : ℕ × ℕ, a q * (p.1 ^ q.1 * p.2 ^ q.2)
/-- Coefficients of `∂_y`, `∂_z`. -/
def Dy (a : Arr) : Arr := fun q => (q.1 + 1) * a (q.1 + 1, q.2)
def Dz (a : Arr) : Arr := fun q => (q.2 + 1) * a (q.1, q.2 + 1)

def box (c : ℝ) : Set Pt := {p | |p.1| < c ∧ |p.2| < c}
/-- The closed half ball. -/
def ball : Set Pt := {p | 0 ≤ p.1 ∧ p.1 + p.2 ^ 2 ≤ 1}

/-! ## One variable -/

def ev1 (l : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, l n * x ^ n
def WS1 (r : ℝ) (l : ℕ → ℝ) : Prop := Summable fun n => |l n| * r ^ n
def wn1 (r : ℝ) (l : ℕ → ℝ) : ℝ := ∑' n, |l n| * r ^ n

/-! ## Holomorphic functions of `ζ = z + i ϖ`

For real `A`, `Σ A_k ζ^k = ev (reA A) + i ϖ ev (imA A)`. The exterior map needs positive and negative powers; `ζ⁻¹` is the
point `inv p = (y/ρ², z/ρ)` with `ϖ` replaced by `-ϖ`, `ρ = y + z²`. -/

def reA (A : ℕ → ℝ) : Arr := fun q => (-1) ^ q.1 * ((2 * q.1 + q.2).choose (2 * q.1) : ℝ) * A (2 * q.1 + q.2)
def imA (A : ℕ → ℝ) : Arr := fun q => (-1) ^ q.1 * ((2 * q.1 + 1 + q.2).choose (2 * q.1 + 1) : ℝ) * A (2 * q.1 + 1 + q.2)
def inv (p : Pt) : Pt := (p.1 / (p.1 + p.2 ^ 2) ^ 2, p.2 / (p.1 + p.2 ^ 2))
/-- `Re (Σ A_k ζ^k + Σ A'_k ζ^{-k})` -/
def cP (A A' : ℕ → ℝ) (p : Pt) : ℝ := ev (reA A) p + ev (reA A') (inv p)
/-- `Im (Σ A_k ζ^k + Σ A'_k ζ^{-k}) / ϖ` -/
def cQ (A A' : ℕ → ℝ) (p : Pt) : ℝ := ev (imA A) p - ev (imA A') (inv p) / (p.1 + p.2 ^ 2)

/-! ## The core statement -/

/-- All unknowns as coefficients. `A`, `A'`: positive and negative powers of the conformal map
`f = ζ + e² (Σ A_k ζ^k + Σ A'_k ζ^{-k})`. -/
structure Raw where
  (u α b k χ : Arr) (A A' l B : ℕ → ℝ) (τ : ℝ)

def Raw.toScaled (w : Raw) : Scaled where
  u2 := ev w.u
  α := ev w.α
  bh := ev w.b
  kh := ev w.k
  χ := ev w.χ
  P1 := cP w.A w.A'
  Q1 := cQ w.A w.A'
  L := ev1 w.l
  B := ev1 w.B
  τ := w.τ

/-- Bounds of the coefficients. `r` is a radius of convergence of the laws, at least twice as large as `|s| = |y χ|`. -/
structure Raw.Ok (w : Raw) (C c r : ℝ) : Prop where
  hu : WS c w.u ∧ wn c w.u ≤ C
  hα : WS c w.α ∧ wn c w.α ≤ C
  hb : WS c w.b ∧ wn c w.b ≤ C
  hk : WS c w.k ∧ wn c w.k ≤ C
  hχ : WS c w.χ ∧ wn c w.χ ≤ C
  hA : WS1 (2 * c) w.A ∧ wn1 (2 * c) w.A ≤ C
  hA' : WS1 (2 * c) w.A' ∧ wn1 (2 * c) w.A' ≤ C
  hl : WS1 r w.l ∧ wn1 r w.l ≤ C
  hB : WS1 r w.B ∧ wn1 r w.B ≤ C
  hτ : |w.τ| ≤ C
  l0 : w.l 0 = 0
  range : ∀ p ∈ ball, |p.1 * ev w.χ p| ≤ r / 2
  rot : ∃ p : Pt, 0 < p.1 ∧ p.1 + p.2 ^ 2 < 1 ∧ ev1 w.l (p.1 * ev w.χ p) ≠ 0

/-- `Data.Solves` without the Cauchy-Riemann equations. Same formulas, same names. -/
structure Rows (d : Data) : Prop where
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
  bU : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.F p = d.FK p ∧ rad d.F p = rad d.FK p
  bα : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.α p = d.aK p ∧ rad d.α p = rad d.aK p
  bβ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.R p = d.Q p ∧ rad d.R p = rad d.Q p
  bk : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → Real.exp (2 * d.k p) = d.EK p
  bχ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.χ p = 0
  bp : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → d.twoP p = 0

/-- **What the existence argument has to deliver**: coefficients with bounds, and the equations. No cut-off, no smoothness, no
Cauchy-Riemann equations. -/
def CoreExistence : Prop :=
  ∃ C c r e1 : ℝ, 1 < c ∧ 0 < r ∧ 0 < e1 ∧
    ∀ e, 0 < e → e < e1 → ∃ w : Raw, w.Ok C c r ∧ Rows (w.toScaled.toData e)

end ExB

end

end KerrPerfectFluid
