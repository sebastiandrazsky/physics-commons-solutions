import KerrSource.Geometry.Data
import KerrSource.Geometry.Spin

/-! # The two halves of the proof and the scaled problem

`GeometryMain` and `ExistenceMain` are the two halves of the proof as propositions. `ScaledExistence` states, for `M = e` and `a = j e`,
the existence result of Theorem 1.2 of the written proof in the form that is needed here: smooth fields on the whole plane and
bounds that do not depend on `e`. -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

variable [Spin]

/-! ## The two halves -/

def GeometryMain : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε → ∃ s : Source, s.IsKerrSource

def ExistenceMain : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ ε > 0, ∃ d : Data, d.IsSol δ ∧ d.Small δ ε

theorem kerr_of_halves (hG : GeometryMain) (hE : ExistenceMain) : ∃ s : Source, s.IsKerrSource := by
  obtain ⟨δ, h0, h1, h⟩ := hE
  obtain ⟨ε, he, hg⟩ := hG δ h0 h1
  obtain ⟨d, hd, hs⟩ := h ε he
  exact hg d hd hs

/-! ## The scaled problem -/

/-- The equations and boundary conditions of `Data.IsSol`, without smoothness, signs and normalisations. -/
structure Data.Solves (d : Data) (δ : ℝ) : Prop where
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
  cr1 : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| < δ → 2 * dy d.P p = -dz d.Q p
  cr2 : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| < δ → d.Q p + 2 * p.1 * dy d.Q p = dz d.P p
  bU : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.F p = d.FK p ∧ rad d.F p = rad d.FK p
  bα : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.α p = d.aK p ∧ rad d.α p = rad d.aK p
  bβ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.R p = d.Q p ∧ rad d.R p = rad d.Q p
  bk : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → Real.exp (2 * d.k p) = d.EK p
  bχ : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → d.χ p = 0
  bp : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → d.twoP p = 0

/-- In the notation of that file `u2 = U₁ + e u`, `bh = β₁ + b`,
`kh = β₁ + κ`, and `f = ζ + e² (P1 + i ϖ Q1)`, all multiplied by cut-offs away from the closed ball. -/
structure Scaled where
  (u2 α bh kh χ P1 Q1 : Pt → ℝ) (L B : ℝ → ℝ) (τ : ℝ)

namespace Scaled

/-- `ε_s = (3e/4π)(1 - 16e/5)`. -/
def epss (e : ℝ) : ℝ := 3 * e / (4 * Real.pi) * (1 - 16 * e / 5)
/-- `c₀ = (3e/4π)^{1/2} e`. -/
def c0 (e : ℝ) : ℝ := Real.sqrt (3 * e / (4 * Real.pi)) * e

variable (S : Scaled) (e : ℝ)

/-- `q(s)² = e^{-2e}(1 + e³ τ) + 2 e² B(s)`. -/
def q2 (s : ℝ) : ℝ := Real.exp (-2 * e) * (1 + e ^ 3 * S.τ) + 2 * e ^ 2 * S.B s

/-- Formula (4.1) of the written proof: `w_φ = c₀ L(ψ/c₀)`, `w_t = -ε_s^{1/2} q(ψ/c₀)`. -/
def toData : Data where
  M := e
  a := Spin.j * e
  eps := epss e
  U p := e * (p.1 + p.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 p
  α p := e ^ 2 * S.α p
  β p := e ^ 2 * S.bh p
  k p := e ^ 2 * S.kh p
  χ p := c0 e * S.χ p
  P p := p.2 + e ^ 2 * S.P1 p
  Q p := 1 + e ^ 2 * S.Q1 p
  Wt x := -(Real.sqrt (epss e) * c0 e) * ∫ s in (0:ℝ)..(x / c0 e), Real.sqrt (S.q2 e s)
  Wp x := c0 e ^ 2 * ∫ s in (0:ℝ)..(x / c0 e), S.L s

/-- Value and first derivatives bounded by `C` at `p`. -/
def Bd1 (C : ℝ) (f : Pt → ℝ) (p : Pt) : Prop := |f p| ≤ C ∧ |dy f p| ≤ C ∧ |dz f p| ≤ C

/-- Smoothness and bounds that do not depend on `e`. Second derivatives occur only for `χ`. -/
structure Bounded (δ C : ℝ) : Prop where
  smu : ContDiff ℝ ∞ S.u2
  smα : ContDiff ℝ ∞ S.α
  smb : ContDiff ℝ ∞ S.bh
  smk : ContDiff ℝ ∞ S.kh
  smχ : ContDiff ℝ ∞ S.χ
  smP : ContDiff ℝ ∞ S.P1
  smQ : ContDiff ℝ ∞ S.Q1
  smL : ContDiff ℝ ∞ S.L
  smB : ContDiff ℝ ∞ S.B
  L0 : S.L 0 = 0
  bτ : |S.τ| ≤ C
  laws : ∀ s, |S.L s| ≤ C ∧ |deriv S.L s| ≤ C ∧ |deriv (deriv S.L) s| ≤ C ∧ |S.B s| ≤ C ∧ |deriv S.B s| ≤ C
  /-- everywhere, because `Data.IsSol.R_pos` is asked everywhere -/
  glob : ∀ p, |S.bh p| ≤ C
  fields : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 →
    Bd1 C S.u2 p ∧ Bd1 C S.α p ∧ Bd1 C S.bh p ∧ Bd1 C S.kh p ∧ Bd1 C S.χ p ∧ Bd1 C (dy S.χ) p ∧ Bd1 C (dz S.χ) p
  collar : ∀ p : Pt, 0 ≤ p.1 → |p.1 + p.2 ^ 2 - 1| ≤ δ → Bd1 C S.P1 p ∧ Bd1 C S.Q1 p
  rot : ∃ p : Pt, 0 < p.1 ∧ p.1 + p.2 ^ 2 < 1 ∧ S.L (p.1 * S.χ p) ≠ 0

end Scaled

/-- **The analytic half as one statement.** Bounds first, then all small `e`. -/
def ScaledExistence : Prop :=
  ∃ C δ e1 : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < e1 ∧
    ∀ e, 0 < e → e < e1 → ∃ S : Scaled, S.Bounded δ C ∧ (S.toData e).Solves δ

/-! ## Analytic statements that stand alone -/

namespace Analytic

/-- `Φ_c(t) = Σ (-t)^k / (k! (c)_k)`. -/
def Phi (c t : ℝ) : ℝ := ∑' k : ℕ, (-t) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)

/-- `t` is the first positive zero of `Φ_{7/2}`, that is `λ²/4` with `λ` the first positive zero of `j₂`. -/
def IsT1 (t : ℝ) : Prop := 0 < t ∧ Phi (7 / 2) t = 0 ∧ ∀ s, 0 ≤ s → s < t → 0 < Phi (7 / 2) s

def lam (t : ℝ) : ℝ := 2 * Real.sqrt t
def Amp (t : ℝ) : ℝ := Spin.j * (5 / (2 * lam t))
/-- The radial profile `G` of Section 5 of the written proof, as a function of `ρ = r²`. -/
def G (t ρ : ℝ) : ℝ := 1 - Phi (5 / 2) (t * ρ) / Phi (5 / 2) t
def M (t ρ : ℝ) : ℝ := ρ ^ 2 * G t ρ

end Analytic

end

end KerrPerfectFluid
