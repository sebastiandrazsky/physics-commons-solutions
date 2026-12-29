import KerrSource.Core.CoreExistence

/-! # There is a perfect-fluid source of the Kerr metric -/

namespace KerrPerfectFluid

variable [Spin]

theorem exists_kerrSource : ∃ s : Source, s.IsKerrSource := ExB.kerr_of_core ExA.coreExistence

end KerrPerfectFluid
