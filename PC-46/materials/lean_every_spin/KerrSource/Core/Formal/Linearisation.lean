import KerrSource.Core.Formal.LinearOperator
import KerrSource.Core.Formal.InteriorSymmetry

/-! # The formal solution: linearisation, symmetry and compatibility of the rows -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- **Linearisation.** A change of order `k ≥ 1` enters the rows of order `k` through `𝖯_{Ξ₀}` only. -/
theorem lin_step {t : ℝ} (b : Base t) (w : St) (ho : w.Over b) (k : ℕ) (hk : 1 ≤ k) (d : Dt) (K : ℕ) (hK : k + 1 ≤ K) :
    (∀ j < k, ∀ i, PowerSeries.coeff j (((w.pert k d).ia t).rows K i) = PowerSeries.coeff j ((w.ia t).rows K i)) ∧
    (∀ i, PowerSeries.coeff k (((w.pert k d).ia t).rows K i) = PowerSeries.coeff k ((w.ia t).rows K i) + linI b d i) ∧
    (∀ j < k, ∀ i, PowerSeries.coeff j ((w.pert k d).ba.rows K epr i) = PowerSeries.coeff j (w.ba.rows K epr i)) ∧
    ∀ i, PowerSeries.coeff k ((w.pert k d).ba.rows K epr i) = PowerSeries.coeff k (w.ba.rows K epr i) + linB b d i := Formal1.lin_step b w ho k hk d K hK

/-- The rows are symmetric where the unknowns are. -/
theorem rows_sym (t : ℝ) (w : St) (n K k : ℕ) (hw : w.Adm n) (hk : k < n) : (∀ i, Sym (PowerSeries.coeff k ((w.ia t).rows K i))) ∧
    SyS (PowerSeries.coeff k (w.ba.rows K epr 0)) ∧ SyS (PowerSeries.coeff k (w.ba.rows K epr 5)) ∧
    SyS (PowerSeries.coeff k (w.ba.rows K epr 6)) := Formal1.rows_sym t w n K k hw hk

/-- **The rows for `α`, `V_α` and for `F`, `V_F` are compatible.** On `S`: `∂ = -2T∂_T`, `∂p₁ = q₁ - p₁`, `∂p₂ = p₂ - q₂`. -/
theorem rows_pair {t : ℝ} (b : Base t) (w : St) (ho : w.Over b) (n K : ℕ) (hw : w.Sol t n) (hw' : w.Adm (n + 1)) (hK : n + 1 ≤ K) :
    Pair (PowerSeries.coeff n (w.ba.rows K epr 1)) (PowerSeries.coeff n (w.ba.rows K epr 2)) ∧
    Pair (PowerSeries.coeff n (w.ba.rows K epr 3 + w.ba.rows K epr 0))
      (PowerSeries.coeff n (w.ba.rows K epr 4 + cF (1 / 2) * w.ba.rows K epr 0)) := Formal1.rows_pair b w ho n K hw hw' hK

end

end ExA

end KerrPerfectFluid
