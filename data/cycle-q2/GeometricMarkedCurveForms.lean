import Proposal.GeometricMarkedCurveStructure
import Proposal.GeometricLiteralNativeChernCocycle
import Proposal.GeometricSchemeCotangentMaps

/-! Pullback of ordinary one-forms along the actual marked curve inclusion.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open CycleQ2LiteralNativeDifferentialSections CycleQ2SeedSectionSheafCurveBinding
open CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineChartSections

namespace CycleQ2LiteralMovingResidueAdjunction.AffineFrame
abbrev CurveRing (t : Fin 3 → ℂ) (W : Surface.Opens) := Γ(Curve t, (curveToSurface t) ⁻¹ᵁ W)

local instance surfaceAlgebra (W : Surface.Opens) : Algebra ℂ Γ(Surface,W) :=
  sectionAlgebra Surface.sheaf globalCoefficient W

local instance curveAlgebra (t : Fin 3 → ℂ) (W : Surface.Opens) : Algebra ℂ (CurveRing t W) :=
  sectionAlgebra (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ W)

theorem curveMap_constants {W : Surface.Opens} (t : Fin 3 → ℂ) (c : ℂ) :
    (curveToSurface t).app W (algebraMap ℂ Γ(Surface,W) c) = algebraMap ℂ (CurveRing t W) c :=
  coefficientOn_app (curveToSurface t) (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1) W c

end CycleQ2LiteralMovingResidueAdjunction.AffineFrame

namespace CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2GeometricSchemeDifferentialMap
open CycleQ2LiteralNativeChernCocycle CycleQ2GeometricModuleLocalIso
attribute [local instance] surfaceAlgebra curveAlgebra
variable (t : Fin 3 → ℂ)
abbrev curveForms := addSheaf (curveDifferentials t)
abbrev imageCurveForms := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (curveToSurface t).base).obj (curveForms t)

/-- The actual pullback of complex one-forms along the moving closed immersion. -/
def pullbackForms : differentialAddSheaf ⟶ imageCurveForms t :=
  (SheafOfModules.toSheaf Surface.ringCatSheaf).map (schemeDifferentialMap (curveToSurface t)
    (curveCoefficient t) globalCoefficient (fun _ c => curveMap_constants t c))

end CycleQ2LiteralMovingResidueCurve
end
#print axioms CycleQ2LiteralMovingResidueCurve.pullbackForms
