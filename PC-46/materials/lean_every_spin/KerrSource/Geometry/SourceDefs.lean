import KerrSource.Geometry.Param
import KerrSource.Geometry.Jets
import KerrSource.Geometry.Near
import KerrSource.Geometry.Pull
import KerrSource.Geometry.KerrPull
import KerrSource.Geometry.Misc
import KerrSource.Geometry.Chart
import KerrSource.Geometry.Angle

/-! Definitions for the geometric half: regular quotients, jets, the chart, the interior metric and the source. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable (d : Data)

/-! ## Regular quotients -/

def hWt : Pt → ℝ := divY fun p => d.Wt (d.ψ p)
def hWp : Pt → ℝ := divY (divY fun p => d.Wp (d.ψ p))
/-- `w_φ / y`. -/
def hwp : Pt → ℝ := divY d.wp
def fht (p : Pt) : ℝ := 16 * Real.pi * d.m p / d.R p *
  ((-1 / d.F p + d.F p * p.1 * d.α p ^ 2 / d.R p ^ 2) * d.hWt p + d.F p * d.α p * p.1 * d.hWp p / d.R p ^ 2)
def fhp (p : Pt) : ℝ := 16 * Real.pi * d.m p * d.F p / d.R p ^ 3 * (d.α p * d.hWt p + d.hWp p)
def ct : Pt → ℝ := vert d.fht
def cp : Pt → ℝ := vert d.fhp
/-- `(R² - e^{2k}) / y`. -/
def Dq : Pt → ℝ := divY fun p => d.R p ^ 2 - Real.exp (2 * d.k p)
/-- Regular form of `2 p`. -/
def tp (p : Pt) : ℝ := d.wt p ^ 2 / d.F p - d.F p * p.1 * (d.hwp p + d.α p * d.wt p) ^ 2 / d.R p ^ 2
  - (4 * (d.χ p + p.1 * dy d.χ p) ^ 2 + p.1 * dz d.χ p ^ 2) / (d.m p * d.R p ^ 2) - d.eps

def pt (q : Space) : Pt := (q 1 ^ 2, q 2)

def cf : Cyl.Fields where
  F q := d.F (pt q)
  F2 q := 2 * q 1 * dy d.F (pt q)
  F3 q := dz d.F (pt q)
  om q := d.om (pt q)
  om2 q := 2 * q 1 * dy d.om (pt q)
  om3 q := dz d.om (pt q)
  Y q := q 1 * d.R (pt q)
  Y2 q := d.R (pt q) + 2 * q 1 ^ 2 * dy d.R (pt q)
  Y3 q := q 1 * dz d.R (pt q)
  m q := d.m (pt q)
  m2 q := 2 * q 1 * dy d.m (pt q)
  m3 q := dz d.m (pt q)
  Kt q := d.ct (pt q)
  Kt2 q := 2 * q 1 * dy d.ct (pt q)
  Kt3 q := dz d.ct (pt q)
  Kp q := d.cp (pt q)
  Kp2 q := 2 * q 1 * dy d.cp (pt q)
  Kp3 q := dz d.cp (pt q)
  a q := q 1 * d.fht (pt q) - d.om (pt q) * (q 1 * d.fhp (pt q))
  b q := q 1 * d.fhp (pt q)

def cw (q : Space) : Cyl.Matter where
  wt := d.wt (pt q)
  wp := d.wp (pt q)
  wt1 := d.wt1 (pt q)
  wp1 := d.wp1 (pt q)
  Wt := d.Wt (d.ψ (pt q))
  Wp := d.Wp (d.ψ (pt q))
  ps2 := 2 * q 1 * dy d.ψ (pt q)
  ps3 := dz d.ψ (pt q)
  ps22 := 2 * dy d.ψ (pt q) + 4 * q 1 ^ 2 * dy (dy d.ψ) (pt q)
  ps23 := 2 * q 1 * dy (dz d.ψ) (pt q)
  ps33 := dz (dz d.ψ) (pt q)
  eps := d.eps

/-- Second jet of `f(ϖ², z)`. -/
def j22 (f : Pt → ℝ) (q : Space) : ℝ := 2 * dy f (pt q) + 4 * q 1 ^ 2 * dy (dy f) (pt q)
def j23 (f : Pt → ℝ) (q : Space) : ℝ := 2 * q 1 * dy (dz f) (pt q)
def j33 (f : Pt → ℝ) (q : Space) : ℝ := dz (dz f) (pt q)

def cs (q : Space) : Cyl.Second where
  F22 := j22 d.F q
  F23 := j23 d.F q
  F33 := j33 d.F q
  om22 := j22 d.om q
  om23 := j23 d.om q
  om33 := j33 d.om q
  Y22 := q 1 * (6 * dy d.R (pt q) + 4 * q 1 ^ 2 * dy (dy d.R) (pt q))
  Y23 := dz d.R (pt q) + 2 * q 1 ^ 2 * dy (dz d.R) (pt q)
  Y33 := q 1 * dz (dz d.R) (pt q)
  m22 := j22 d.m q
  m23 := j23 d.m q
  m33 := j33 d.m q
  Kt22 := j22 d.ct q
  Kt23 := j23 d.ct q
  Kt33 := j33 d.ct q
  Kp22 := j22 d.cp q
  Kp23 := j23 d.cp q
  Kp33 := j33 d.cp q
  a2 := Cyl.valA2 d.cf (d.cw q) q
  a3 := Cyl.valA3 d.cf (d.cw q) q
  b2 := Cyl.valB2 d.cf (d.cw q) q
  b3 := Cyl.valB3 d.cf (d.cw q) q

/-- `A / ϖ` and `B`, where `Θ = A - iB`. -/
def Ah (p : Pt) : ℝ := d.F p ^ 2 * (p.1 * dz d.α p ^ 2 - 4 * (d.α p + p.1 * dy d.α p) ^ 2) / (2 * d.R p)
  - 2 * d.R p * (dz d.U p ^ 2 - 4 * p.1 * dy d.U p ^ 2)
  + 2 * (dz d.k p * dz d.R p - 2 * dy d.k p * (d.R p + 2 * p.1 * dy d.R p))
  + (6 * dy d.R p + 4 * p.1 * dy (dy d.R) p - dz (dz d.R) p)
  + 8 * Real.pi * (p.1 * dz d.χ p ^ 2 - 4 * (d.χ p + p.1 * dy d.χ p) ^ 2) / d.R p
def Bh (p : Pt) : ℝ := 2 * p.1 * d.F p ^ 2 * (d.α p + p.1 * dy d.α p) * dz d.α p / d.R p
  - 8 * p.1 * d.R p * dy d.U p * dz d.U p
  + 2 * ((d.R p + 2 * p.1 * dy d.R p) * dz d.k p + 2 * p.1 * dz d.R p * dy d.k p)
  - 2 * (dz d.R p + 2 * p.1 * dy (dz d.R) p)
  + 32 * Real.pi * p.1 * (d.χ p + p.1 * dy d.χ p) * dz d.χ p / d.R p
/-- `q = i ζ Θ`, `ζ = z + i ϖ`. -/
def qf (ζ : ℂ) : ℂ :=
  ⟨ζ.re * d.Bh (ζ.im ^ 2, ζ.re) - ζ.im ^ 2 * d.Ah (ζ.im ^ 2, ζ.re),
   ζ.im * (ζ.re * d.Ah (ζ.im ^ 2, ζ.re) + d.Bh (ζ.im ^ 2, ζ.re))⟩
/-- Jump of the radial derivative of `k`. -/
def nu (p : Pt) : ℝ := rad d.k p - rad d.EK p / (2 * d.EK p)

def pc (x : Space) : Pt := (x 0 ^ 2 + x 1 ^ 2, x 2)
/-- `ϖ² dφ`, `dz`, and `dt + c^t dz - ω (dφ + c^φ dz)`. -/
def vph (x : Space) : Vector := ![0, -x 1, x 0, 0]
def vdz : Vector := ![0, 0, 0, 1]
def vpt (x : Space) : Vector := ![1, d.α (pc x) * x 1, -(d.α (pc x) * x 0),
  d.ct (pc x) - d.α (pc x) * (pc x).1 * d.cp (pc x)]
def gpre (x : Space) : Components := Matrix.of fun i j =>
  -d.F (pc x) * d.vpt x i * d.vpt x j + d.m (pc x) * Matrix.diagonal ![0, 1, 1, 1] i j
  + (d.Dq (pc x) * vph x i * vph x j + d.R (pc x) ^ 2 * d.cp (pc x) * (vph x i * vdz j + vdz i * vph x j)
      + d.R (pc x) ^ 2 * (pc x).1 * d.cp (pc x) ^ 2 * vdz i * vdz j) / d.F (pc x)
/-- `v_z`. -/
def vz (p : Pt) : ℝ := -(2 * (d.χ p + p.1 * dy d.χ p)) / d.R p
/-- The covector `w` and the vector `w^♯`. -/
def wpre (x : Space) : Vector :=
  let p := pc x
  ![d.wt p, -d.hwp p * x 1 + dz d.χ p / d.R p * x 0, d.hwp p * x 0 + dz d.χ p / d.R p * x 1,
    d.wt p * d.ct p + d.hwp p * p.1 * d.cp p + d.vz p]
def upre (x : Space) : Vector :=
  let p := pc x
  let c := d.F p * (d.α p * d.wt p + d.hwp p) / d.R p ^ 2 - d.cp p * d.vz p / d.m p
  ![(-1 / d.F p + d.F p * p.1 * d.α p ^ 2 / d.R p ^ 2) * d.wt p + d.F p * d.α p * p.1 * d.hwp p / d.R p ^ 2
      - d.ct p * d.vz p / d.m p,
    -c * x 1 + dz d.χ p / (d.R p * d.m p) * x 0, c * x 0 + dz d.χ p / (d.R p * d.m p) * x 1, d.vz p / d.m p]
def cyl (q : Space) : Space := ![q 1 * Real.cos (q 0), q 1 * Real.sin (q 0), q 2]

/-- Kerr-Schild angle minus Weyl angle: `Φ = φ - rot`, `d(-rot)/dρ = a / (ρ² + ka)`; `ang (x, σ) = ∫_1^x ds/(s² + σ)`. -/
def rot (x : Space) : ℝ := -d.a * ang (d.rho (pc x), d.ka)
def Psi0 (x : Space) : Space :=
  let p := pc x
  let r := d.rho p
  let A := x 0 * Real.cos (d.rot x) + x 1 * Real.sin (d.rot x)
  let B := x 1 * Real.cos (d.rot x) - x 0 * Real.sin (d.rot x)
  let w := Real.sqrt (r ^ 2 + d.ka)
  ![d.Q p / w * ((r + d.M) * A - d.a * B), d.Q p / w * ((r + d.M) * B + d.a * A), (r + d.M) * d.P p / r]
/-- `dh0/dρ = 2 M (ρ + M) / (ρ² + ka)`. -/
def h0 (x : Space) : ℝ := d.M * Real.log (d.rho (pc x) ^ 2 + d.ka) + 2 * d.M ^ 2 * ang (d.rho (pc x), d.ka)
def bump (δ : ℝ) (x : Space) : ℝ := Real.smoothTransition (2 - (2 * (sq x - 1) / δ) ^ 2)
def Psi (δ : ℝ) (x : Space) : Space := x + bump δ x • (d.Psi0 x - x)
def hT (δ : ℝ) (x : Space) : ℝ := bump δ x * d.h0 x

/-! ## The source -/

variable (δ : ℝ) (e : Space ≃ₜ Space)

def J (x : Space) : Components := jac (d.hT δ) (d.Psi δ) x
def gin (X : Space) : Components := ((d.J δ (e.symm X))⁻¹)ᵀ * d.gpre (e.symm X) * (d.J δ (e.symm X))⁻¹
def src : Source where
  mass := d.M
  spin := d.a
  surface X := sq (e.symm X) - 1
  metric X := if sq (e.symm X) - 1 ≤ 0 then d.gin δ e X else kerrSchild d.M d.a X
  density X := d.tp (pc (e.symm X)) / 2 + d.eps
  pressure X := d.tp (pc (e.symm X)) / 2
  velocity X := (Real.sqrt (d.tp (pc (e.symm X)) + d.eps))⁻¹ • (d.J δ (e.symm X) *ᵥ d.upre (e.symm X))
  eos ρ := ρ - d.eps

/-- Everything known about the data and the chart. -/
structure Good (κ : ℝ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 2
  sol : d.IsSol δ
  small : d.Small δ (1 / 100)
  M_small : d.M ≤ 1 / 100
  he : ∀ x, e x = d.Psi δ x
  hsm : ContDiff ℝ ∞ e.symm
  near : ∀ x, ‖e x - x‖ ≤ κ
  Jnear : ∀ x i j, |d.J δ x i j - (1 : Components) i j| ≤ κ
  gnear : ∀ x, sq x ≤ 1 → ∀ i j, |d.gpre x i j - minkowski i j| ≤ κ

end Data

end

end KerrPerfectFluid
