import KerrSource.Geometry.CylRicci

/-! The reduced field equations at one point, in jets of `F = e^{2U}`, `ω`, `Y`, `m`, `ψ`, and the
two consequences: the frame Ricci tensor is that of the fluid, and the Bianchi identity for `Θ = A - iB`. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

namespace Cyl

/-- Values at one point: `w_A(ψ)`, their ψ-derivatives, the primitives `W_A(ψ)`, the 2-jet of `ψ`, and `ε_s`. -/
structure Matter where
  (wt wp wt1 wp1 Wt Wp ps2 ps3 ps22 ps23 ps33 eps : ℝ)

noncomputable section

variable (f : Fields) (s : Second) (w : Matter) (x : Space)

def eqU : ℝ :=
  ((((f.F x) ^ 2 * ((f.om2 x) ^ 2 + (f.om3 x) ^ 2)) / (2 * (f.Y x) ^ 2)) + ((((f.F2 x * f.Y2 x) / (2 * f.F x)) + ((s.F22 * f.Y x) / (2 * f.F x)) + (((-1) * (f.F2 x) ^ 2 * f.Y x) / (2 * (f.F x) ^ 2))) / f.Y x) + ((((f.F3 x * f.Y3 x) / (2 * f.F x)) + ((s.F33 * f.Y x) / (2 * f.F x)) + (((-1) * (f.F3 x) ^ 2 * f.Y x) / (2 * (f.F x) ^ 2))) / f.Y x) + (((-1) * f.m x * (((-1) * 4 * f.F x * w.eps * Real.pi) + (((-1) * 128 * (w.Wt) ^ 2 * (Real.pi) ^ 2) / (f.Y x) ^ 2) + (8 * Real.pi * (w.wt) ^ 2))) / f.F x))

def eqO : ℝ :=
  ((((f.F x) ^ 2 * s.om22) / f.Y x) + (((f.F x) ^ 2 * s.om33) / f.Y x) + (((-1) * (f.F x) ^ 2 * f.Y2 x * f.om2 x) / (f.Y x) ^ 2) + (((-1) * (f.F x) ^ 2 * f.Y3 x * f.om3 x) / (f.Y x) ^ 2) + ((2 * f.F x * f.F2 x * f.om2 x) / f.Y x) + ((2 * f.F x * f.F3 x * f.om3 x) / f.Y x) + ((16 * f.F x * f.m x * Real.pi * ((((-1) * 16 * w.Wt * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 2) + (w.wt * ((f.om x * w.wt) + w.wp)))) / f.Y x))

def eqY : ℝ :=
  ((8 * f.Y x * f.m x * Real.pi * (((f.F x * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + w.eps + (((-1) * (w.wt) ^ 2) / f.F x))) + s.Y22 + s.Y33 + (((-1) * 128 * f.m x * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / f.Y x))

def eqK : ℝ :=
  ((((f.F x) ^ 2 * ((f.om2 x) ^ 2 + (f.om3 x) ^ 2)) / (2 * (f.Y x) ^ 2)) + (8 * w.eps * f.m x * Real.pi) + (s.m22 / f.m x) + (s.m33 / f.m x) + (((-1) * (f.m2 x) ^ 2) / (f.m x) ^ 2) + (((-1) * (f.m3 x) ^ 2) / (f.m x) ^ 2) + ((s.Y22 + s.Y33) / f.Y x) + ((256 * f.m x * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / (f.Y x) ^ 2) + ((8 * Real.pi * ((w.ps2) ^ 2 + (w.ps3) ^ 2)) / (f.Y x) ^ 2) + (s.F22 / f.F x) + (s.F33 / f.F x) + (((-1) * 2 * f.m x * (((-1) * 4 * f.F x * w.eps * Real.pi) + (((-1) * 128 * (w.Wt) ^ 2 * (Real.pi) ^ 2) / (f.Y x) ^ 2) + (8 * Real.pi * (w.wt) ^ 2))) / f.F x) + (((-1) * (f.F2 x) ^ 2) / (2 * (f.F x) ^ 2)) + (((-1) * (f.F3 x) ^ 2) / (2 * (f.F x) ^ 2)))

def thA : ℝ :=
  ((((f.F x) ^ 2 * (((-1) * (f.om2 x) ^ 2) + (f.om3 x) ^ 2)) / (2 * f.Y x)) + ((-1) * 2 * f.Y x * ((((-1) * (f.F2 x) ^ 2) / (4 * (f.F x) ^ 2)) + ((f.F3 x) ^ 2 / (4 * (f.F x) ^ 2)))) + ((-1) * 2 * f.Y2 x * ((f.m2 x / (2 * f.m x)) + (f.F2 x / (2 * f.F x)))) + s.Y22 + (2 * f.Y3 x * ((f.m3 x / (2 * f.m x)) + (f.F3 x / (2 * f.F x)))) + ((-1) * s.Y33) + ((8 * Real.pi * (((-1) * (w.ps2) ^ 2) + (w.ps3) ^ 2)) / f.Y x))

def thB : ℝ :=
  ((((f.F x) ^ 2 * f.om2 x * f.om3 x) / f.Y x) + (2 * f.Y2 x * ((f.m3 x / (2 * f.m x)) + (f.F3 x / (2 * f.F x)))) + ((-1) * 2 * s.Y23) + (2 * f.Y3 x * ((f.m2 x / (2 * f.m x)) + (f.F2 x / (2 * f.F x)))) + ((16 * Real.pi * w.ps2 * w.ps3) / f.Y x) + (((-1) * f.F2 x * f.F3 x * f.Y x) / (f.F x) ^ 2))

def eqPsi : ℝ :=
  ((f.Y x * f.m x * (((f.F x * ((f.om x * w.wt) + w.wp) * ((f.om x * w.wt1) + w.wp1)) / (f.Y x) ^ 2) + (((-1) * w.wt * w.wt1) / f.F x))) + (((-1) * 16 * f.m x * Real.pi * (((f.F x * (w.Wp + (w.Wt * f.om x)) * ((f.om x * w.wt) + w.wp)) / (f.Y x) ^ 2) + (((-1) * w.Wt * w.wt) / f.F x))) / f.Y x) + (w.ps22 / f.Y x) + (w.ps33 / f.Y x) + (((-1) * f.Y2 x * w.ps2) / (f.Y x) ^ 2) + (((-1) * f.Y3 x * w.ps3) / (f.Y x) ^ 2))

def valA : ℝ :=
  (((-1) * 16 * w.Wt * f.m x * Real.pi) / (f.F x * f.Y x))

def valB : ℝ :=
  ((16 * f.F x * f.m x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3)

def valA2 : ℝ :=
  ((((-1) * 16 * w.Wt * f.m2 x * Real.pi) / (f.F x * f.Y x)) + ((16 * w.Wt * f.Y2 x * f.m x * Real.pi) / (f.F x * (f.Y x) ^ 2)) + (((-1) * 16 * f.m x * Real.pi * w.ps2 * w.wt) / (f.F x * f.Y x)) + ((16 * f.F2 x * w.Wt * f.m x * Real.pi) / ((f.F x) ^ 2 * f.Y x)))

def valA3 : ℝ :=
  ((((-1) * 16 * w.Wt * f.m3 x * Real.pi) / (f.F x * f.Y x)) + ((16 * w.Wt * f.Y3 x * f.m x * Real.pi) / (f.F x * (f.Y x) ^ 2)) + (((-1) * 16 * f.m x * Real.pi * w.ps3 * w.wt) / (f.F x * f.Y x)) + ((16 * f.F3 x * w.Wt * f.m x * Real.pi) / ((f.F x) ^ 2 * f.Y x)))

def valB2 : ℝ :=
  (((16 * f.F x * w.Wt * f.m x * f.om2 x * Real.pi) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * f.om x * Real.pi * w.ps2 * w.wt) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * Real.pi * w.ps2 * w.wp) / (f.Y x) ^ 3) + ((16 * f.F x * f.m2 x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3) + (((-1) * 48 * f.F x * f.Y2 x * f.m x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 4) + ((16 * f.F2 x * f.m x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3))

def valB3 : ℝ :=
  (((16 * f.F x * w.Wt * f.m x * f.om3 x * Real.pi) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * f.om x * Real.pi * w.ps3 * w.wt) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * Real.pi * w.ps3 * w.wp) / (f.Y x) ^ 3) + ((16 * f.F x * f.m3 x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3) + (((-1) * 48 * f.F x * f.Y3 x * f.m x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 4) + ((16 * f.F3 x * f.m x * Real.pi * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3))

def eqY2 (Y222 Y233 : ℝ) : ℝ :=
  (((8 * f.F x * f.m x * Real.pi * w.ps2 * w.wp1 * ((2 * f.om x * w.wt) + (2 * w.wp))) / f.Y x) + (((-1) * 128 * f.F x * f.m x * (Real.pi) ^ 2 * w.ps2 * w.wp * ((2 * w.Wp) + (2 * w.Wt * f.om x))) / (f.Y x) ^ 3) + (f.F2 x * ((8 * f.Y x * f.m x * Real.pi * (((((f.om x * w.wt) + w.wp)) ^ 2 / (f.Y x) ^ 2) + ((w.wt) ^ 2 / (f.F x) ^ 2))) + (((-1) * 128 * f.m x * (Real.pi) ^ 2 * ((((w.Wp + (w.Wt * f.om x))) ^ 2 / (f.Y x) ^ 2) + ((w.Wt) ^ 2 / (f.F x) ^ 2))) / f.Y x))) + (8 * f.Y x * f.m x * Real.pi * w.ps2 * w.wt1 * (((2 * f.F x * f.om x * ((f.om x * w.wt) + w.wp)) / (f.Y x) ^ 2) + (((-1) * 2 * w.wt) / f.F x))) + (f.Y2 x * ((((-1) * 16 * f.F x * f.m x * Real.pi * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + ((256 * f.F x * f.m x * (Real.pi) ^ 2 * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 4) + (8 * f.m x * Real.pi * (((f.F x * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + w.eps + (((-1) * (w.wt) ^ 2) / f.F x))) + ((128 * f.m x * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / (f.Y x) ^ 2))) + Y222 + Y233 + (f.m2 x * ((8 * f.Y x * Real.pi * (((f.F x * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + w.eps + (((-1) * (w.wt) ^ 2) / f.F x))) + (((-1) * 128 * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / f.Y x))) + (f.om2 x * ((((-1) * 256 * f.F x * w.Wt * f.m x * (Real.pi) ^ 2 * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * Real.pi * w.wt * ((f.om x * w.wt) + w.wp)) / f.Y x))) + (((-1) * 128 * f.m x * (Real.pi) ^ 2 * w.ps2 * w.wt * (((2 * f.F x * f.om x * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 2) + (((-1) * 2 * w.Wt) / f.F x))) / f.Y x))

def eqY3 (Y223 Y333 : ℝ) : ℝ :=
  (((8 * f.F x * f.m x * Real.pi * w.ps3 * w.wp1 * ((2 * f.om x * w.wt) + (2 * w.wp))) / f.Y x) + (((-1) * 128 * f.F x * f.m x * (Real.pi) ^ 2 * w.ps3 * w.wp * ((2 * w.Wp) + (2 * w.Wt * f.om x))) / (f.Y x) ^ 3) + (f.F3 x * ((8 * f.Y x * f.m x * Real.pi * (((((f.om x * w.wt) + w.wp)) ^ 2 / (f.Y x) ^ 2) + ((w.wt) ^ 2 / (f.F x) ^ 2))) + (((-1) * 128 * f.m x * (Real.pi) ^ 2 * ((((w.Wp + (w.Wt * f.om x))) ^ 2 / (f.Y x) ^ 2) + ((w.Wt) ^ 2 / (f.F x) ^ 2))) / f.Y x))) + (8 * f.Y x * f.m x * Real.pi * w.ps3 * w.wt1 * (((2 * f.F x * f.om x * ((f.om x * w.wt) + w.wp)) / (f.Y x) ^ 2) + (((-1) * 2 * w.wt) / f.F x))) + Y223 + (f.Y3 x * ((((-1) * 16 * f.F x * f.m x * Real.pi * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + ((256 * f.F x * f.m x * (Real.pi) ^ 2 * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 4) + (8 * f.m x * Real.pi * (((f.F x * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + w.eps + (((-1) * (w.wt) ^ 2) / f.F x))) + ((128 * f.m x * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / (f.Y x) ^ 2))) + Y333 + (f.m3 x * ((8 * f.Y x * Real.pi * (((f.F x * (((f.om x * w.wt) + w.wp)) ^ 2) / (f.Y x) ^ 2) + w.eps + (((-1) * (w.wt) ^ 2) / f.F x))) + (((-1) * 128 * (Real.pi) ^ 2 * (((f.F x * ((w.Wp + (w.Wt * f.om x))) ^ 2) / (f.Y x) ^ 2) + (((-1) * (w.Wt) ^ 2) / f.F x))) / f.Y x))) + (f.om3 x * ((((-1) * 256 * f.F x * w.Wt * f.m x * (Real.pi) ^ 2 * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 3) + ((16 * f.F x * f.m x * Real.pi * w.wt * ((f.om x * w.wt) + w.wp)) / f.Y x))) + (((-1) * 128 * f.m x * (Real.pi) ^ 2 * w.ps3 * w.wt * (((2 * f.F x * f.om x * (w.Wp + (w.Wt * f.om x))) / (f.Y x) ^ 2) + (((-1) * 2 * w.Wt) / f.F x))) / f.Y x))

def thA2 (Y222 Y233 : ℝ) : ℝ :=
  ((((-1) * (f.F x) ^ 2 * f.om2 x * s.om22) / f.Y x) + (((f.F x) ^ 2 * s.om23 * f.om3 x) / f.Y x) + (f.F2 x * (((f.F x * (((-1) * (f.om2 x) ^ 2) + (f.om3 x) ^ 2)) / f.Y x) + ((-1) * 2 * f.Y x * (((f.F2 x) ^ 2 / (2 * (f.F x) ^ 3)) + (((-1) * (f.F3 x) ^ 2) / (2 * (f.F x) ^ 3)))) + ((f.F2 x * f.Y2 x) / (f.F x) ^ 2) + (((-1) * f.F3 x * f.Y3 x) / (f.F x) ^ 2))) + (s.F22 * ((((-1) * f.Y2 x) / f.F x) + ((f.F2 x * f.Y x) / (f.F x) ^ 2))) + (s.F23 * ((f.Y3 x / f.F x) + (((-1) * f.F3 x * f.Y x) / (f.F x) ^ 2))) + (f.Y2 x * ((((-1) * (f.F x) ^ 2 * (((-1) * (f.om2 x) ^ 2) + (f.om3 x) ^ 2)) / (2 * (f.Y x) ^ 2)) + (((-1) * 8 * Real.pi * (((-1) * (w.ps2) ^ 2) + (w.ps3) ^ 2)) / (f.Y x) ^ 2) + ((f.F2 x) ^ 2 / (2 * (f.F x) ^ 2)) + (((-1) * (f.F3 x) ^ 2) / (2 * (f.F x) ^ 2)))) + (((-1) * f.Y2 x * s.m22) / f.m x) + (s.Y22 * ((((-1) * f.m2 x) / f.m x) + (((-1) * f.F2 x) / f.F x))) + Y222 + (s.Y23 * ((f.m3 x / f.m x) + (f.F3 x / f.F x))) + ((-1) * Y233) + ((f.Y3 x * s.m23) / f.m x) + (f.m2 x * (((f.Y2 x * f.m2 x) / (f.m x) ^ 2) + (((-1) * f.Y3 x * f.m3 x) / (f.m x) ^ 2))) + (((-1) * 16 * Real.pi * w.ps2 * w.ps22) / f.Y x) + ((16 * Real.pi * w.ps23 * w.ps3) / f.Y x))

def thA3 (Y223 Y333 : ℝ) : ℝ :=
  ((((-1) * (f.F x) ^ 2 * f.om2 x * s.om23) / f.Y x) + (((f.F x) ^ 2 * f.om3 x * s.om33) / f.Y x) + (s.F23 * ((((-1) * f.Y2 x) / f.F x) + ((f.F2 x * f.Y x) / (f.F x) ^ 2))) + (f.F3 x * (((f.F x * (((-1) * (f.om2 x) ^ 2) + (f.om3 x) ^ 2)) / f.Y x) + ((-1) * 2 * f.Y x * (((f.F2 x) ^ 2 / (2 * (f.F x) ^ 3)) + (((-1) * (f.F3 x) ^ 2) / (2 * (f.F x) ^ 3)))) + ((f.F2 x * f.Y2 x) / (f.F x) ^ 2) + (((-1) * f.F3 x * f.Y3 x) / (f.F x) ^ 2))) + (s.F33 * ((f.Y3 x / f.F x) + (((-1) * f.F3 x * f.Y x) / (f.F x) ^ 2))) + (((-1) * f.Y2 x * s.m23) / f.m x) + Y223 + (s.Y23 * ((((-1) * f.m2 x) / f.m x) + (((-1) * f.F2 x) / f.F x))) + (f.Y3 x * ((((-1) * (f.F x) ^ 2 * (((-1) * (f.om2 x) ^ 2) + (f.om3 x) ^ 2)) / (2 * (f.Y x) ^ 2)) + (((-1) * 8 * Real.pi * (((-1) * (w.ps2) ^ 2) + (w.ps3) ^ 2)) / (f.Y x) ^ 2) + ((f.F2 x) ^ 2 / (2 * (f.F x) ^ 2)) + (((-1) * (f.F3 x) ^ 2) / (2 * (f.F x) ^ 2)))) + ((f.Y3 x * s.m33) / f.m x) + (s.Y33 * ((f.m3 x / f.m x) + (f.F3 x / f.F x))) + ((-1) * Y333) + (f.m3 x * (((f.Y2 x * f.m2 x) / (f.m x) ^ 2) + (((-1) * f.Y3 x * f.m3 x) / (f.m x) ^ 2))) + (((-1) * 16 * Real.pi * w.ps2 * w.ps23) / f.Y x) + ((16 * Real.pi * w.ps3 * w.ps33) / f.Y x))

def thB2 (Y223 : ℝ) : ℝ :=
  ((((f.F x) ^ 2 * f.om2 x * s.om23) / f.Y x) + (((f.F x) ^ 2 * s.om22 * f.om3 x) / f.Y x) + (f.F2 x * (((2 * f.F x * f.om2 x * f.om3 x) / f.Y x) + (((-1) * f.F2 x * f.Y3 x) / (f.F x) ^ 2) + (((-1) * f.F3 x * f.Y2 x) / (f.F x) ^ 2) + ((2 * f.F2 x * f.F3 x * f.Y x) / (f.F x) ^ 3))) + (s.F22 * ((f.Y3 x / f.F x) + (((-1) * f.F3 x * f.Y x) / (f.F x) ^ 2))) + (s.F23 * ((f.Y2 x / f.F x) + (((-1) * f.F2 x * f.Y x) / (f.F x) ^ 2))) + (f.Y2 x * ((((-1) * (f.F x) ^ 2 * f.om2 x * f.om3 x) / (f.Y x) ^ 2) + (((-1) * 16 * Real.pi * w.ps2 * w.ps3) / (f.Y x) ^ 2) + (((-1) * f.F2 x * f.F3 x) / (f.F x) ^ 2))) + ((f.Y2 x * s.m23) / f.m x) + (s.Y22 * ((f.m3 x / f.m x) + (f.F3 x / f.F x))) + ((-1) * 2 * Y223) + (s.Y23 * ((f.m2 x / f.m x) + (f.F2 x / f.F x))) + ((f.Y3 x * s.m22) / f.m x) + (f.m2 x * ((((-1) * f.Y2 x * f.m3 x) / (f.m x) ^ 2) + (((-1) * f.Y3 x * f.m2 x) / (f.m x) ^ 2))) + ((16 * Real.pi * w.ps2 * w.ps23) / f.Y x) + ((16 * Real.pi * w.ps22 * w.ps3) / f.Y x))

def thB3 (Y233 : ℝ) : ℝ :=
  ((((f.F x) ^ 2 * f.om2 x * s.om33) / f.Y x) + (((f.F x) ^ 2 * s.om23 * f.om3 x) / f.Y x) + (s.F23 * ((f.Y3 x / f.F x) + (((-1) * f.F3 x * f.Y x) / (f.F x) ^ 2))) + (f.F3 x * (((2 * f.F x * f.om2 x * f.om3 x) / f.Y x) + (((-1) * f.F2 x * f.Y3 x) / (f.F x) ^ 2) + (((-1) * f.F3 x * f.Y2 x) / (f.F x) ^ 2) + ((2 * f.F2 x * f.F3 x * f.Y x) / (f.F x) ^ 3))) + (s.F33 * ((f.Y2 x / f.F x) + (((-1) * f.F2 x * f.Y x) / (f.F x) ^ 2))) + ((f.Y2 x * s.m33) / f.m x) + (s.Y23 * ((f.m3 x / f.m x) + (f.F3 x / f.F x))) + ((-1) * 2 * Y233) + (f.Y3 x * ((((-1) * (f.F x) ^ 2 * f.om2 x * f.om3 x) / (f.Y x) ^ 2) + (((-1) * 16 * Real.pi * w.ps2 * w.ps3) / (f.Y x) ^ 2) + (((-1) * f.F2 x * f.F3 x) / (f.F x) ^ 2))) + ((f.Y3 x * s.m23) / f.m x) + (s.Y33 * ((f.m2 x / f.m x) + (f.F2 x / f.F x))) + (f.m3 x * ((((-1) * f.Y2 x * f.m3 x) / (f.m x) ^ 2) + (((-1) * f.Y3 x * f.m2 x) / (f.m x) ^ 2))) + ((16 * Real.pi * w.ps2 * w.ps33) / f.Y x) + ((16 * Real.pi * w.ps23 * w.ps3) / f.Y x))

end

variable {f : Fields} {s : Second} {w : Matter} {x : Space}

/-- Covector of the flow in the frame. -/
noncomputable def wh (f : Fields) (w : Matter) (x : Space) : Vector :=
  ![w.wt, w.wp + f.om x * w.wt, w.ps3 / f.Y x, -w.ps2 / f.Y x]

set_option maxHeartbeats 4000000 in
theorem frame_fluid (F0 : 0 < f.F x) (Y0 : 0 < f.Y x) (m0 : 0 < f.m x)
    (ha : f.a x = valA f w x) (hb : f.b x = valB f w x) (ha2 : s.a2 = valA2 f w x) (ha3 : s.a3 = valA3 f w x)
    (hb2 : s.b2 = valB2 f w x) (hb3 : s.b3 = valB3 f w x)
    (hU : eqU f s w x = 0) (ho : eqO f s w x = 0) (hY : eqY f s w x = 0) (hk : eqK f s w x = 0)
    (hA : thA f s w x = 0) (hB : thB f s w x = 0) (i j : Fin 4) :
    RR f x s i j = 8 * Real.pi * (wh f w x i * wh f w x j) + 4 * Real.pi * w.eps * G f x i j := by
  have e00 : ∀ {a b c : ℝ}, a - b - c = 0 → a = b + c := fun h => by linarith
  fin_cases i <;> fin_cases j <;> simp only [RR, wh, G] <;> mat_simp <;>
    (try rw [ha]) <;> (try rw [hb]) <;> (try rw [ha2]) <;> (try rw [ha3]) <;> (try rw [hb2]) <;> (try rw [hb3])
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (f.F x / f.m x) * hU
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (-f.Y x / (2 * f.F x * f.m x)) * ho
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (-f.Y x / (2 * f.F x * f.m x)) * ho
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (f.Y x ^ 2 / (f.F x * f.m x)) * hU - (f.Y x / (f.F x * f.m x)) * hY
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) hU - hk / 2 - (1 / (2 * f.Y x)) * hA
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (1 / (2 * f.Y x)) * hB
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · simp only [valA, valB, valA2, valA3, valB2, valB3]; field_simp; ring1
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) (1 / (2 * f.Y x)) * hB
  · (try simp only [valA, valB]); simp only [eqU, eqO, eqY, eqK, thA, thB] at hU ho hY hk hA hB; linear_combination (norm := (field_simp; ring1)) hU - hk / 2 + (1 / (2 * f.Y x)) * hA

set_option maxHeartbeats 8000000 in
/-- The Bianchi identity, first part: `A_z + B_ϖ = 16π ψ_z Res` modulo the equations. -/
theorem bianchi1 (F0 : 0 < f.F x) (Y0 : 0 < f.Y x) (m0 : 0 < f.m x) {Y223 Y333 : ℝ}
    (hU : eqU f s w x = 0) (ho : eqO f s w x = 0) (hY : eqY f s w x = 0) (hk : eqK f s w x = 0)
    (hY3 : eqY3 f w x Y223 Y333 = 0) :
    thA3 f s w x Y223 Y333 + thB2 f s w x Y223 = 16 * Real.pi * w.ps3 * eqPsi f w x := by
  simp only [eqU, eqO, eqY, eqK, eqY3, thA3, thB2, eqPsi] at *
  linear_combination (norm := (field_simp; ring1)) (-2 * f.F3 x * f.Y x / f.F x) * hU + f.om3 x * ho
    + (f.m3 x / f.m x - f.Y3 x / f.Y x + f.F3 x / f.F x) * hY + f.Y3 x * hk - hY3

set_option maxHeartbeats 8000000 in
/-- The Bianchi identity, second part: `A_ϖ - B_z = -16π ψ_ϖ Res` modulo the equations. -/
theorem bianchi2 (F0 : 0 < f.F x) (Y0 : 0 < f.Y x) (m0 : 0 < f.m x) {Y222 Y233 : ℝ}
    (hU : eqU f s w x = 0) (ho : eqO f s w x = 0) (hY : eqY f s w x = 0) (hk : eqK f s w x = 0)
    (hY2 : eqY2 f w x Y222 Y233 = 0) :
    thA2 f s w x Y222 Y233 - thB3 f s w x Y233 = -(16 * Real.pi * w.ps2 * eqPsi f w x) := by
  simp only [eqU, eqO, eqY, eqK, eqY2, thA2, thB3, eqPsi] at *
  linear_combination (norm := (field_simp; ring1)) (2 * f.F2 x * f.Y x / f.F x) * hU - f.om2 x * ho
    + (-f.m2 x / f.m x + f.Y2 x / f.Y x - f.F2 x / f.F x) * hY - f.Y2 x * hk + hY2

end Cyl

end KerrPerfectFluid
