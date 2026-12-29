import Mathlib

open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Vector := Fin 4 → ℝ
abbrev Components := Matrix (Fin 4) (Fin 4) ℝ

def minkowski : Components := Matrix.diagonal ![-1, 1, 1, 1]

def metricPair (g : Components) (v w : Vector) : ℝ := dotProduct v (g *ᵥ w)

def lorentzian (g : Components) : Prop :=
  ∃ frame : Components, frame.det ≠ 0 ∧ g = frame.transpose * minkowski * frame

def rotate (θ : ℝ) (x : Space) : Space :=
  ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

def rotationJacobian (θ : ℝ) : Components :=
  !![1, 0, 0, 0;
     0, Real.cos θ, -Real.sin θ, 0;
     0, Real.sin θ, Real.cos θ, 0;
     0, 0, 0, 1]

def axialGenerator (x : Space) : Vector := ![0, -x 1, x 0, 0]

/-- Positive-branch oblate radial coordinate in Cartesian Kerr–Schild coordinates. -/
def kerrRadius (a : ℝ) (x : Space) : ℝ :=
  let d := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  Real.sqrt ((d + Real.sqrt (d ^ 2 + 4 * a ^ 2 * x 2 ^ 2)) / 2)

def exteriorRadiusLimit (m a : ℝ) : ℝ :=
  if a ^ 2 ≤ m ^ 2 then m + Real.sqrt (m ^ 2 - a ^ 2) else 0

/-- The Kerr metric for positive `kerrRadius`, in signature `(-,+,+,+)`. -/
def kerrSchild (m a : ℝ) (x : Space) : Components :=
  let r := kerrRadius a x
  let k : Vector := ![1, (r * x 0 + a * x 1) / (r ^ 2 + a ^ 2),
    (r * x 1 - a * x 0) / (r ^ 2 + a ^ 2), x 2 / r]
  let factor := 2 * m * r ^ 3 / (r ^ 4 + a ^ 2 * x 2 ^ 2)
  fun i j => minkowski i j + factor * k i * k j

/-- Coordinate derivatives of stationary fields have zero time component. -/
def stationaryPartial (i : Fin 4) (f : Space → ℝ) (x : Space) : ℝ :=
  Fin.cases 0 (fun j => fderiv ℝ f x (Pi.single j 1)) i

/-- `christoffel g x k i j` denotes Γᵏᵢⱼ. -/
def christoffel (g : Space → Components) (x : Space) (k i j : Fin 4) : ℝ :=
  let inverse := (g x)⁻¹
  (∑ l, inverse k l *
    (stationaryPartial i (fun y => g y l j) x +
     stationaryPartial j (fun y => g y i l) x -
     stationaryPartial l (fun y => g y i j) x)) / 2

def ricci (g : Space → Components) (x : Space) : Components :=
  let connection := christoffel g
  fun i j => ∑ k, (
    stationaryPartial k (fun y => connection y k i j) x -
    stationaryPartial j (fun y => connection y k i k) x +
    ∑ l, (connection x k k l * connection x l i j -
          connection x k j l * connection x l i k))

def einsteinTensor (g : Space → Components) (x : Space) : Components :=
  let curvature := ricci g x
  let inverse := (g x)⁻¹
  let scalar := ∑ i, ∑ j, inverse i j * curvature i j
  fun i j => curvature i j - scalar * g x i j / 2

def stressEnergy (g : Components) (u : Vector) (ρ p : ℝ) : Components :=
  let lower := g *ᵥ u
  fun i j => (ρ + p) * lower i * lower j + p * g i j

/-- Stationary fields on spacetime ℝ × ℝ³, with `surface < 0` in the material interior. -/
structure Source where
  mass : ℝ
  spin : ℝ
  surface : Space → ℝ
  metric : Space → Components
  density : Space → ℝ
  pressure : Space → ℝ
  velocity : Space → Vector
  eos : ℝ → ℝ

def Source.interior (s : Source) : Set Space := {x | s.surface x < 0}
def Source.body (s : Source) : Set Space := {x | s.surface x ≤ 0}
def Source.boundary (s : Source) : Set Space := {x | s.surface x = 0}
def Source.exterior (s : Source) : Set Space := {x | 0 < s.surface x}

structure Source.IsKerrSource (s : Source) : Prop where
  positiveMass : 0 < s.mass
  nonzeroSpin : s.spin ≠ 0
  smoothSurface : ContDiff ℝ ∞ s.surface
  regularSurface : ∀ x ∈ s.boundary, fderiv ℝ s.surface x ≠ 0
  connectedInterior : IsConnected s.interior
  compactBody : IsCompact s.body
  connectedExterior : IsConnected s.exterior
  invariantSurface : ∀ θ x, s.surface (rotate θ x) = s.surface x
  lorentzSignature : ∀ x, lorentzian (s.metric x)
  stationaryFieldTimelike : ∀ x, s.metric x 0 0 < 0
  spacelikeTimeSlices : ∀ x, ((s.metric x)⁻¹) 0 0 < 0
  metricAxial : ∀ θ x,
    (rotationJacobian θ).transpose * s.metric (rotate θ x) * rotationJacobian θ = s.metric x
  globalC1 : ContDiff ℝ 1 s.metric
  interiorSmooth : ContDiffOn ℝ ∞ s.metric s.interior
  bodyC2 : ContDiffOn ℝ 2 s.metric s.body
  exteriorKerr : ∀ x, 0 ≤ s.surface x →
    exteriorRadiusLimit s.mass s.spin < kerrRadius s.spin x ∧
    s.metric x = kerrSchild s.mass s.spin x
  densityC1 : ContDiffOn ℝ 1 s.density s.body
  pressureC1 : ContDiffOn ℝ 1 s.pressure s.body
  velocityC1 : ContDiffOn ℝ 1 s.velocity s.body
  matterAxial : ∀ θ x, x ∈ s.body →
    s.density (rotate θ x) = s.density x ∧ s.pressure (rotate θ x) = s.pressure x ∧
    s.velocity (rotate θ x) = rotationJacobian θ *ᵥ s.velocity x
  positiveDensity : ∀ x ∈ s.interior, 0 < s.density x
  nonnegativePressure : ∀ x ∈ s.body, 0 ≤ s.pressure x
  pressureFreeBoundary : ∀ x ∈ s.boundary, s.pressure x = 0
  futureUnitVelocity : ∀ x ∈ s.body,
    0 < s.velocity x 0 ∧ metricPair (s.metric x) (s.velocity x) (s.velocity x) = -1
  noBoundaryFlow : ∀ x ∈ s.boundary,
    fderiv ℝ s.surface x (fun j : Fin 3 => s.velocity x j.succ) = 0
  fluidRotation : ∃ x ∈ s.interior,
    metricPair (s.metric x) (s.velocity x) (axialGenerator x) ≠ 0
  eosC1 : ContDiffOn ℝ 1 s.eos (Set.Ici 0)
  causalEos : ∀ ρ > 0, 0 ≤ deriv s.eos ρ ∧ deriv s.eos ρ ≤ 1
  pressureLaw : ∀ x ∈ s.body, s.pressure x = s.eos (s.density x)
  einsteinEquation : ∀ x ∈ s.interior,
    einsteinTensor s.metric x =
      (8 * Real.pi) • stressEnergy (s.metric x) (s.velocity x) (s.density x) (s.pressure x)

end

end KerrPerfectFluid
