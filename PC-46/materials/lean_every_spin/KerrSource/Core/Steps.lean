import KerrSource.Core.Estimate.Apriori
import KerrSource.Core.Explicit.Solution
import KerrSource.Core.Estimate.Continuity
import KerrSource.Core.Formal.FormalExistence
import KerrSource.Core.Fold.PathExistence
import KerrSource.Core.Real.RealSolution

/-! # The seven steps of the proof of `CoreExistence`

`fx_exists`: constants and explicit solution. `formal_exists`: formal solution. `path_exists`: adapted path. `apriori`: estimate
that does not depend on the order of truncation. `size_cont` and `boot`: continuity argument. `core_of_bounded`: real solution. -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- The same radii with another `ν`. -/
def Par.wν {fx : Fx} (p : Par fx) (ν : I01) : Par fx := { p with ν := ν, νnn := ν.2.1, νle := ν.2.2 }

/-- The constants of the profile and the explicit solution. -/
theorem fx_exists : Nonempty Fx := fx_exists'

/-- **The formal solution**, order by order. -/
theorem formal_exists {t : ℝ} (ht : Analytic.IsT1 t) (b : Base t) (hb : b.Lead) : ∃ w : St, w.Over b ∧ ∀ n, w.Sol t n :=
  formal_exists' ht b hb

/-- **The adapted path** exists as a formal series in `μ`. -/
theorem path_exists (fx : Fx) : ∃ C : ℝ≥0, ∀ R : Rd fx, C ≤ R.Ro → ∀ w : St, w.Over fx.b → (∀ n, w.Adm n) → ∃ u : Pth R,
    ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ≤ C * ENNReal.ofReal R.Ro⁻¹ ∧
    ∀ (ϖ ν : ℝ) (N : ℕ) (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 ≤ ν) (h4 : ν ≤ 1) (h5 : 0 < N),
      Par.Adp ⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ u w := path_exists' fx

/-- **The a priori estimate.** First `δ` and `R₁`, then `Ro` and `ϖ`, then `r₀` and `ν₀`; nothing depends on `N`. -/
theorem apriori (fx : Fx) (δm : ℝ≥0) (hm : 0 < δm) : ∃ δ R1 : ℝ≥0, 0 < δ ∧ δ ≤ δm ∧ 1 ≤ δ * R1 ∧ ∀ Ro ϖ : ℝ, R1 ≤ Ro → 0 < ϖ → ϖ ≤ δ → ∃ r0 ν0 : ℝ≥0, 0 < r0 ∧ r0 ≤ 1 ∧ 0 < ν0 ∧ ν0 ≤ 1 ∧
    ∀ p : Par fx, p.Ro = Ro → p.ϖ = ϖ → ∀ (u : Pth p.toRd) (w : St), p.In u δ r0 ν0 w →
      p.sz u w ≤ r0 / 2 ∧ p.pN u ≤ δ / 2 := apriori' fx δm hm

/-- The size is a continuous function of `ν`, and it vanishes for `ν = 0`. -/
theorem size_cont {fx : Fx} (p : Par fx) (u : Pth p.toRd) (w : St) (hw : w.Sol fx.t p.N) (ho : w.Over fx.b) :
    Continuous (fun ν : I01 => (p.wν ν).sz u w) ∧ Continuous (fun ν : I01 => (p.wν ν).pN u) ∧ (p.wν 0).sz u w = 0 ∧
      (p.wν 0).pN u = ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ := size_cont' p u w hw ho

/-- Continuity argument. -/
theorem boot {f g : I01 → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g) {r δ ν0 : ℝ≥0} (hr : 0 < r) (hδ : 0 < δ)
    (f0 : f 0 ≤ r / 2) (g0 : g 0 ≤ δ / 2)
    (step : ∀ ν : I01, (ν : ℝ) ≤ ν0 → f ν ≤ r → g ν ≤ δ → f ν ≤ r / 2 ∧ g ν ≤ δ / 2) :
    ∀ ν : I01, (ν : ℝ) ≤ ν0 → f ν ≤ r ∧ g ν ≤ δ := boot' hf hg hr hδ f0 g0 step

/-- **The real solution.** A formal solution with bounds that do not depend on `N`, on a small path, gives the core statement. -/
theorem core_of_bounded (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (w : St) (ho : w.Over fx.b) (hw : ∀ n, w.Sol fx.t n) (R : Rd fx) (ϖ ν : ℝ) (h1 : 0 < ϖ)
    (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (u : Pth R) (r0 : ℝ≥0) (hr : r0 ≤ 1)
    (hb : ∀ N (h5 : 0 < N), Par.sz ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w ≤ r0 ∧ Par.Sm ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ δ u),
    ExB.CoreExistence := core_of_bounded' fx

end

end ExA

end KerrPerfectFluid
