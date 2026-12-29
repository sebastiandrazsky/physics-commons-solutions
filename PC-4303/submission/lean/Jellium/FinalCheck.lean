import Jellium.Final
import Jellium.Uniqueness

/-! The final statement, the theorem and the axioms it uses. -/

#print Jellium.E3
#print Jellium.energy
#print Jellium.outerPotential
#print Jellium.IsEquilibrium
#print Jellium.IsCrystal
#print Jellium.bccLattice
#print Jellium.IsBCCLattice
#print Jellium.FinalStatement
#check (Jellium.final_theorem : Jellium.FinalStatement)
#print axioms Jellium.final_theorem
#check @Jellium.not_every_equilibrium_isBCCLattice
#print axioms Jellium.not_every_equilibrium_isBCCLattice
#check @Jellium.isBCCLattice_iff
#print axioms Jellium.isBCCLattice_iff
#check @Jellium.FinalStatement.strongStatement
#print axioms Jellium.FinalStatement.strongStatement
#check @Jellium.FinalStatement.mainStatement
#print axioms Jellium.FinalStatement.mainStatement
#check @Jellium.trap_violates_field_bound
#print axioms Jellium.trap_violates_field_bound
#check @Jellium.final_potential_unique
#print axioms Jellium.final_potential_unique
#check @Jellium.empty_violates_density
#print axioms Jellium.empty_violates_density
