import KerrSource

/-! `exists_regularKerrSource` proves the registered statement. It has no hypothesis. -/

/-! Run `lake env lean Check.lean` after `lake build`. The answer must name three axioms only: `propext`, `Classical.choice`
and `Quot.sound`, the standard axioms of Lean with classical logic. -/

#check @exists_regularKerrSource
#print axioms exists_regularKerrSource
#check @KerrPerfectFluid.kerrSource_family
#print axioms KerrPerfectFluid.kerrSource_family
