import Proposal.GeometricLiteralProjectiveBinding
import Proposal.GeometricSpecializedCurveCoordinateChart
import Proposal.GeometricSeedConeSection
import Proposal.GeometricSeedProjectiveImageCocycle
import Proposal.GeometricSurfaceProjectiveCoefficients
import Proposal.GeometricAffineChartSections

/-! The marked curve, its map to the literal surface and its complex
differentials. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace CycleQ2SeedSectionCurveRows
abbrev seed := CycleQ2SeedConeSection.seed
end CycleQ2SeedSectionCurveRows

namespace CycleQ2SeedSectionSheafCurveBinding
open CycleQ2SeedSectionCurveRows CycleQ2SeedProjectiveImageCocycle
  CycleQ2SpecializedProjectiveCurve CycleQ2GeometricSurfaceAdjunction
attribute [local instance] CycleQ2SpecializedProjectiveCurve.nativePointSurfaceCommRing
  CycleQ2SpecializedProjectiveCurve.nativeSpecializedCurveCommRing

/-- The existing specialized curve, with its existing target transported
through the original identity-on-polynomials projective isomorphism. -/
def curveToSurface (t : Fin 3 → ℂ) : specializedCurve seed t ⟶ Surface :=
  specializedCurveToSurface seed t ≫ literalCartierProjectiveIso.hom

instance curveToSurface_isClosedImmersion (t : Fin 3 → ℂ) :
    IsClosedImmersion (curveToSurface t) := by
  dsimp only [curveToSurface]
  infer_instance
end CycleQ2SeedSectionSheafCurveBinding

namespace CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2SeedSectionSheafCurveBinding CycleQ2GeometricAffineChartSections

abbrev Curve (t : Fin 3 → ℂ) := CycleQ2SpecializedProjectiveCurve.specializedCurve CycleQ2SeedSectionCurveRows.seed t

abbrev curveCoefficient (t : Fin 3 → ℂ) :=
  schemeCoefficient ((curveToSurface t) ≫ CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)

end CycleQ2LiteralMovingResidueAdjunction.AffineFrame

namespace CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2GeometricDifferentialSheaf
variable (t : Fin 3 → ℂ)
abbrev curveDifferentials := differentialSheaf (Curve t).sheaf (curveCoefficient t)
end CycleQ2LiteralMovingResidueCurve
end
