import Jellium.FundamentalAux2

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- `1/|x-y|` is `4π` times the fundamental solution of `-Δ` in `ℝ³`. -/
theorem integral_inv_dist_mul_laplacian (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : E3) :
    ∫ x, 1 / dist x y * Δ φ x = -(4 * π) * φ y := by
  have h1 := Fund.tendsto_lhs y (Fund.lap_continuous hφ) (Fund.lap_support hφ hc)
  have h2 := (Fund.tendsto_rhs y hφ.continuous hc).const_mul (-3)
  simp only [Fund.reg_identity _ y hφ hc] at h1
  rw [tendsto_nhds_unique h1 h2]
  ring

theorem integral_normSq_mul_laplacian (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ x, ‖x‖ ^ 2 * Δ φ x = 6 * ∫ x, φ x := by
  have h1 : ∀ (i : Fin 3) (x : E3),
      HasLineDerivAt ℝ (fun z : E3 => ‖z‖ ^ 2) (2 * x i) x (Fund.ee i) := fun i x => by
    simpa using Fund.line_normSq i x 0
  have h2 : ∀ (i : Fin 3) (x : E3),
      HasLineDerivAt ℝ (fun z : E3 => 2 * z i) 2 x (Fund.ee i) := fun i x => by
    have h : HasLineDerivAt ℝ (fun z : E3 => z i) 1 x (Fund.ee i) := by
      simpa using Fund.line_coord i x 0
    exact (HasDerivAt.const_mul 2 h).congr_deriv (mul_one 2)
  rw [Fund.green (u := fun x : E3 => ‖x‖ ^ 2) (u' := fun i x => 2 * x i) (u'' := fun _ _ => 2)
    (by fun_prop) (fun i => by fun_prop) (fun _ => continuous_const) h1 h2 hφ hc,
    ← integral_const_mul]
  norm_num

end Jellium
