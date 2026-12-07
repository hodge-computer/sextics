import Proposal.GeometricMarkedProjectiveTest
import Proposal.GeometricMarkedGysinNumerator

/-! Evaluation of the marked homogeneous double-pole class on the regular moving curve.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedGradientCover

open AlgebraicGeometry CategoryTheory Opposite CycleQ2LiteralAmbientCharts
open CycleQ2MarkedHomogeneousLifts CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralThreefoldTestClass
  CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech
  CycleQ2FiniteCechHOne CycleQ2FiniteCechDescent CycleQ2FiniteCechRefinement
  CycleQ2FiniteCechOneAdditivity CycleQ2LiteralThreefoldTestEdges
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : HasExt.{1} (AbSheaf (show TopCat from Threefold)) := HasExt.standard _

open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralThreefoldCurvePairing

open CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldVertexMotion
  CycleQ2MarkedGysinNumerator.ProjectiveEdge

/-- The homogeneous test and the two-equation graph numerator give the same curve class. -/
theorem projective_numerator (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    timeHodge t ht V hV (qHodge V t projectiveTestClass) =
      cechOneClass (vertexOpen t) (vertexOpen_cover t) (numeratorCochain t V hV ht)
        (numerator_closed t V hV ht) := by
  rw [projectiveTestClass_eq, signed_class t ht V hV, numerator_class]

theorem projective_trace (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) =
      -differentialTrace t hreg (curveClass t) ∧
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t projectiveTestClass)) ≠ 0 := by
  rw [projective_numerator t ht V hV]
  refine ⟨?_, numerator_trace_ne_zero t V hV ht hreg⟩
  rw [numerator_class, map_neg]

end CycleQ2MarkedGradientCover
#print axioms CycleQ2MarkedGradientCover.projective_numerator
#print axioms CycleQ2MarkedGradientCover.projective_trace
