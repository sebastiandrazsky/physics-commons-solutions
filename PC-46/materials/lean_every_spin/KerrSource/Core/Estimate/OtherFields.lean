import KerrSource.Core.Estimate.LawsChiAlpha
import KerrSource.Core.Estimate.OtherFieldsBounds

/-! # The estimates of `b_*`, `k`, `v`, `F_h`, `rr`, `ϑ` and `X`, one after the other -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- Row 3: `Lap₄ b_* = O(ν)`, `b_* = 0` on `S`. Then `h_*`. -/
theorem ch_b (fx : Fx) : Chn fx fun C p u w => p.sz3 u w.bs + ‖p.bd u 3 (by norm_num) w.hs‖ₑ + ‖p.bd u 3 (by norm_num) w.bS‖ₑ ≤
    C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) (fun C => Chain2.K1 C + Chain2.K2 C + Chain2.K1 C) fun C p u w a h => by
    push_cast; rw [add_mul, add_mul]
    exact add_le_add (add_le_add (Chain2.b_bs h a) (Chain2.b_hs h a)) (Chain2.b_bS h a)
/-- `2 Lap₂ k = O(ν)`, `2k = (2 - T - T⁻¹) V_{b_*} + O(ν)` on `S`. -/
theorem ch_k (fx : Fx) : Chn fx fun C p u w => p.szk u w.ks ≤ C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) Chain2.K3 fun _ _ _ _ a h => Chain2.b_ks h a
/-- Row 5 and the row for `F`: `v`. -/
theorem ch_v (fx : Fx) : Chn fx fun C p u w => p.sz3 u (w.dvs fx) ≤ C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) (Chain2.K5 (Chain2.q0 fx)) fun _ _ _ _ a h => Chain2.b_dvs h a
/-- The row for `V_F` gives `F_h` on `S`; `Lap₂ F_h = 0`. -/
theorem ch_F (fx : Fx) : Chn fx fun C p u w => p.sz3 u (w.dFh fx) ≤ C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) (Chain2.K6 (Chain2.q0 fx)) fun _ _ _ _ a h => Chain2.b_dFh h a
/-- `rr`. -/
theorem ch_rr (fx : Fx) : Chn fx fun C p u w => ‖p.bd u 3 (by norm_num) (w.drr fx)‖ₑ ≤ C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) (Chain2.K7 (Chain2.q0 fx)) fun _ _ _ _ a h => Chain2.b_drr h a
/-- The row for the pressure: `ϑ` from `T = 1`, then `X`. -/
theorem ch_X (fx : Fx) : Chn fx fun C p u w => ‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ + ‖p.co (w.dth fx)‖ₑ ≤ C * ENNReal.ofReal p.ν :=
  Chain2.chn_imp (Chain2.fac fx) (fun C => (3 / fx.b.X0).toNNReal * Chain2.KW (Chain2.q0 fx) C + 3 * Chain2.KS (Chain2.q0 fx) C)
    fun _ _ _ _ a h => Chain2.b_X h a

end

end ExA

end KerrPerfectFluid
