import KerrSource.Core.Real.Coefficients
import KerrSource.Core.Real.InteriorRows
import KerrSource.Core.Real.SurfaceRows
import KerrSource.Core.Real.InteriorValues
import KerrSource.Core.Real.SurfaceValues

/-! # The entries of the rows at real points -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- The entries in the interior. -/
theorem vals_int (fx : Fx) (w : St) (ho : w.Over fx.b) (hw : ∀ n, w.Sol fx.t n) (Z ν r : ℝ) (B0 : ℝ≥0) (hB : Bds w Z ν r B0) (C : ℝ) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ν1 < ν ∧ ∀ μ, 0 < μ → μ ≤ ν1 → ∀ (W : ExB.Raw) (au : ExB.Arr), W.Ok C (3 / 2) r → RVal fx.t w μ r W au →
    ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 → ∃ (th : ℝ) (uf : Pt → ℝ) (Qf L1f : ℝ → ℝ) (x : IA ℝ),
      SReg W.toScaled (eμ μ) th uf Qf L1f p ∧ IVal W.toScaled (eμ μ) th uf Qf L1f p x ∧
      ∀ i, Tendsto (fun K => x.rows K i) atTop (𝓝 0) :=
  RV.vals_int' fx.t w hw Z ν r B0 hB C

/-- The entries on `S`. -/
theorem vals_bdy (fx : Fx) (w : St) (ho : w.Over fx.b) (hw : ∀ n, w.Sol fx.t n) (Z ν r : ℝ) (B0 : ℝ≥0) (hB : Bds w Z ν r B0) (C : ℝ) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ν1 < ν ∧ ∀ μ, 0 < μ → μ ≤ ν1 → ∀ (W : ExB.Raw) (au : ExB.Arr), W.Ok C (3 / 2) r → RVal fx.t w μ r W au →
    (∃ th : ℝ, W.toScaled.q2 (eμ μ) 0 = (Real.exp (-eμ μ) * (1 + eμ μ ^ 3 * th)) ^ 2 ∧
      ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → ∃ x : BA ℂ, x.th = th ∧ BVal W.toScaled (eμ μ) μ p x ∧
        (∀ i, Tendsto (fun K => x.rows K ((5 / 8 - 5 / 16 * μ ^ 2 : ℝ) : ℂ) i) atTop (𝓝 0))) ∧
    (∀ᶠ s in 𝓝 0, ContinuousAt W.toScaled.L s) ∧ W.toScaled.L 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContinuousAt W.toScaled.B s :=
  RV.vals_bdy' fx.t w hw Z ν r B0 hB C

end

end ExA

end KerrPerfectFluid
