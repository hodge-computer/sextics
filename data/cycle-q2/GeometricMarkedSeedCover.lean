import Proposal.GeometricLiteralThreefoldCurveTestSections
import Proposal.GeometricCartierEvaluatedProjection
import Proposal.GeometricLiteralAbelJacobiEvaluationDerived
import Proposal.GeometricFiniteCechHOneRefinement

/-! The signed native test restricted to the original twelve vertex opens.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldSurfaceTestLifts
open CycleQ2LiteralProjectiveIntersections
abbrev chartIndex (v : Vertex) : Fin 4 := v.2.succ
end CycleQ2LiteralThreefoldSurfaceTestLifts

namespace CycleQ2LiteralThreefoldVertexMotion
open AlgebraicGeometry CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralProjectiveIntersections
  CycleQ2SeedSectionSheafCurveBinding CycleQ2LiteralNativeGaugeSections CycleQ2SeedSectionCurveRows
  CycleQ2ProjectiveCartierIdeal CycleQ2CartierProjectiveCover CycleQ2SeedProjectiveImageCocycle
  CycleQ2SpecializedCurveCoordinateChart CycleQ2GeometricSurfaceCoefficients
variable (t : Fin 3 → ℂ) (p : Vertex)
theorem vertexWithin : vertexOpen t p ≤ specializedCoordinatePatch seed t p.2.succ := by
  rw [← curveToSurface_preimage_patch]
  apply (curveToSurface t).preimage_mono
  change cover p ≤ Patch p.2
  rw [cover, refinedOpen_eq]
  apply inf_le_right.trans
  exact (congrArg (fun j : Fin 5 => Proj.basicOpen (CycleQ2CartierSurfaceGrading.surfaceGrade 57 1)
    (CycleQ2GeometricCartierNormalLift.surfaceQuotient 57 1 (MvPolynomial.X j)))
    (CycleQ2SeedProjectiveImageChart.remainingIndex_eq p.2)).le

end CycleQ2LiteralThreefoldVertexMotion

namespace CycleQ2LiteralThreefoldCurveEvaluationRefinement
open CategoryTheory AlgebraicGeometry CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralThreefoldVertexPoint CycleQ2LiteralThreefoldSurfaceTestLifts
  CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechRefinement CycleQ2FiniteCechHOne
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem vertex_le_test (v : Vertex) : vertexOpen t v ≤ testCover t V hV (chartIndex v) :=
  (vertexWithin t v).trans (seed_chart_within V t hV (chartIndex v))

variable (ht : AlgebraicIndependent ℚ t)

def nativeTest : One (curveForms t) (vertexOpen t) :=
  restrictOne (testCover t V hV) (vertexOpen t) chartIndex (vertex_le_test t V hV) (evaluatedTest t ht V hV)

theorem nativeTest_closed : IsOneCocycle (curveForms t) (vertexOpen t) (nativeTest t V hV ht) :=
  restrictOne_closed _ _ _ _ _ (evaluatedTest_closed t ht V hV)

theorem nativeTest_edge (u v : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u)
    (hv : W ≤ vertexOpen t v) :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W hu hv =
      edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) (chartIndex u) (chartIndex v) W
        (hu.trans (vertex_le_test t V hV u)) (hv.trans (vertex_le_test t V hV v)) :=
  edgeValue_restrictOne _ _ _ _ _ _ _ _ _ _

end CycleQ2LiteralThreefoldCurveEvaluationRefinement
end
#print axioms CycleQ2LiteralThreefoldCurveEvaluationRefinement.nativeTest_edge
