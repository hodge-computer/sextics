import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricCechThreeForms
import Proposal.GeometricCechTwoRealization

/-! The derived realization of the specialized faces on their projective cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ProjectiveCartierSheaf
open CategoryTheory AlgebraicGeometry CycleQ2FirstOrderSurface CycleQ2ProjectiveColumnFaces
  CycleQ2ProjectiveCartierSpecialization CycleQ2CechThreeForms
  CycleQ2GeometricExteriorSheaf CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineChartSections
  CycleQ2GeometricModuleLocalIso CycleQ2InjectiveCech

local instance (X : Scheme.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

abbrev absoluteThreeForms := addSheaf (exteriorSheaf firstOrderSurface.sheaf
  (differentialSheaf firstOrderSurface.sheaf (schemeCoefficient markedBase)).val 3)

def classOn (cover : iSup markedAtlas = ⊤) : absoluteThreeForms.H' 2 ⊤ :=
  CycleQ2CechTwoRealization.sheafClass markedBase markedAtlas 3 _ (realize markedBase)
    (realize_restrict markedBase) markedFaces marked_closed cover

/-- A boundary in the moving Čech complex is zero after specialization and derived realization. -/
theorem zero_of_moving_zero (cover : iSup markedAtlas = ⊤) (hz : cartierClass = 0) :
    classOn cover = 0 := by
  apply CycleQ2CechTwoRealization.zero_of_cechClass_zero markedBase markedAtlas 3 _ (realize markedBase)
    (realize_restrict markedBase) markedFaces marked_closed cover
  change markedClass = 0
  rw [← specializeH_cartierClass, hz, map_zero]

end CycleQ2ProjectiveCartierSheaf
end
#print axioms CycleQ2ProjectiveCartierSheaf.zero_of_moving_zero
