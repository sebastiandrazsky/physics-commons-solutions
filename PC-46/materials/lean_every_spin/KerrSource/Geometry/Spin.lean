import Mathlib

/-! # The spin ratio `j = a/M > 0` as an instance argument (`variable [Spin]` threads it through all statements) -/

namespace KerrPerfectFluid

class Spin where
  j : ℝ
  pos : 0 < j

theorem Spin.ne [Spin] : Spin.j ≠ 0 := Spin.pos.ne'

end KerrPerfectFluid

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

/-- `positivity` knows `0 < Spin.j`. -/
@[positivity KerrPerfectFluid.Spin.j]
meta def evalSpinJ : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@KerrPerfectFluid.Spin.j $i) =>
    assertInstancesCommute
    pure (.positive q(@KerrPerfectFluid.Spin.pos $i))
  | _, _, _ => throwError "not Spin.j"

end Mathlib.Meta.Positivity

example [KerrPerfectFluid.Spin] : 0 < KerrPerfectFluid.Spin.j * (5 / 2) := by positivity
