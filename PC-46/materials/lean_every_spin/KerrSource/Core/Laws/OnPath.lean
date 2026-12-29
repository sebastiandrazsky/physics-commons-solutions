import KerrSource.Core.Laws.Composition
import KerrSource.Core.Laws.PathFromState
import KerrSource.Core.Laws.Sums
import KerrSource.Core.Laws.LawBounds

/-! # Composition with the laws on an adapted path: summary -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- **Composition without loss**: bounds of `E(s)` along the path, and its leading part `mainL`. -/
theorem law_path (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ → ∀ E,
    (∀ a ≤ 3, p.sN a (p.h u (cpl E w.s)) ≤ C * p.lN a E) ∧ (∀ a ≤ 2, p.iN (a + 1) (p.h u (cpl E w.s)) ≤ C * p.lN a E) ∧
    ∀ a ≤ 2, p.iN (a + 1) (p.h u (cpl E w.s) - p.mainL E) ≤ C * (p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ)) * p.lN a E := LawP.law_path fx

/-- In the core `|s| ≤ Λ Ro²/2`. -/
theorem law_core (fx : Fx) : ∃ C : ℝ≥0, ∀ (p : Par fx) (w : St), ‖p.co (w.dch fx)‖ₑ ≤ 1 → ∀ E, ‖p.co (cpl E w.s)‖ₑ ≤ C * p.lN 0 E := Laws2P.law_core fx

/-- The laws derived from `E` and `be`. The factor `Λ Ro²` belongs to one more power of `x`. -/
theorem law_ops (fx : Fx) : ∃ C : ℝ≥0, ∀ (p : Par fx) (E : Mu ℝ[X]),
    p.lN 0 (mc (scl fun n => n + 1) E) ≤ C * p.lN 2 E ∧ p.lN 2 (mc (scl fun n => 1 / (n + 2)) E) ≤ C * p.lN 2 E ∧
    p.lN 2 (mc (fun q => X * scl (fun n => 1 / (n + 1)) q) E) ≤ C * ENNReal.ofReal (p.Ro ^ 2) * p.lN 0 E ∧
    p.lN 2 (mc (fun q => X * scl (fun n => 1 / ((n + 1) * (n + 2))) q) E) ≤ C * ENNReal.ofReal (p.Ro ^ 2) * p.lN 0 E ∧
    p.lN 0 E ≤ p.lN 2 E := Laws2P.law_ops fx

theorem path_reg (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ →
    p.pN u ≤ C * (ENNReal.ofReal p.Ro⁻¹ + ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx)) := Laws2F.path_reg fx

end

end ExA

end KerrPerfectFluid
