import KerrSource.Core.Setup.Evaluation

/-! # The size of a state relative to the explicit solution -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-! ## Differences to the explicit solution -/

namespace St

variable (fx) (w : St)

def dch : Mu Fld := w.ch - K0 fx.b.ch
def dal : Mu Fld := w.al - K0 fx.b.al
def dvs : Mu Fld := w.vs - K0 fx.b.v
def dFh : Mu Fld := w.Fh - fx.b.st.Fh
def dX : Mu Fld := w.Xs - cF fx.b.X0
def drr : Mu Fld := w.rr - fx.b.st.rr
def dth : Mu Fld := cM w.th - cF fx.b.th

end St

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- The norm of a field of class II (`a = 3`) and of `k` (`a = 1`). -/
def szF (a : ℕ) (F : Mu Fld) : ℝ≥0∞ := p.sN a (p.h u F) + p.sN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F
def sz3 (F : Mu Fld) : ℝ≥0∞ := p.szF u 3 F + p.sN 1 (p.h u (mc Vb F))
def szk (F : Mu Fld) : ℝ≥0∞ := p.szF u 1 F + p.iN 3 (p.h u F)
/-- The norm of `χ - χ₀`. -/
def szc (F : Mu Fld) : ℝ≥0∞ := p.sN 3 (p.h u F) + p.sN 1 (p.h u (mc V F)) + p.sN 1 (p.h u (mc Vb F)) + p.K F

/-- **The size of `w - w₀`.** -/
def sz (w : St) : ℝ≥0∞ := (p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx)) +
  (p.sz3 u w.bs + p.szk u w.ks + p.sz3 u (w.dvs fx) + p.sz3 u (w.dFh fx)) +
  (‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ + ‖p.bd u 3 (by norm_num) (w.drr fx)‖ₑ + ‖p.co (w.dth fx)‖ₑ)

/-- Everything that is assumed of a state in the a priori estimate. -/
structure Ap (w : St) : Prop where
  sol : w.Sol fx.t p.N
  ovr : w.Over fx.b
  adp : p.Adp u w

/-- The estimate that is improved: `size ≤ r₀`, path `≤ δ`, `1/Ro, ϖ ≤ δ`, `ν ≤ ν₀`. -/
structure In (δ r0 ν0 : ℝ≥0) (w : St) : Prop extends p.Ap u w, p.Sm δ u where
  size : p.sz u w ≤ r0
  hν : p.ν ≤ ν0

end Par

end

end ExA

end KerrPerfectFluid
