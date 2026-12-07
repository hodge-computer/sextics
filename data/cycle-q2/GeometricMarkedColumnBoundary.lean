import Proposal.GeometricMarkedColumnSpread
import Proposal.GeometricLiteralMovingChernTrace

/-! The marked upper column after the two canonical residue maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2MarkedColumnSpread
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2LiteralMovingCurveDifferentialNonzero (curveClass differentialTrace)
open CycleQ2LiteralMovingResidueExact (residueConnecting)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2ClosedEmbeddingCohomology (pushHEquiv)
open CycleQ2LiteralCotangentTrace (CanonicalH2 algebraicTrace algebraicTrace_injective)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2CanonicalCubicDiagram (cubicH2)
open CycleQ2IncidenceFirstOrderCanonicalH2 (firstOrderWeightedCubic)
open CycleQ2LiteralSheafOneClasses (chernDerivedClass)
open CycleQ2LiteralCotangentShortExact (cotangentAdditiveShortExact)

local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _
local instance (T : TopCat.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := HasExt.standard _
local instance (X : Scheme.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

variable (t : Fin 3 → ℂ) (hreg : ∀ i, ChartRegular t i)

/-- The marked curve's wedge residue followed by the boundary on the marked surface. -/
def markedSurfaceBoundary (x : (curveForms t).H' 1 ⊤) : CanonicalH2 :=
  residueConnecting t hreg ⊤ (((pushHEquiv (curveToSurface t).base
    (curveToSurface t).isClosedEmbedding (curveForms t) 1) x).comp
    (Ext.mk₀ (curveResidue t hreg)) (add_zero 1))

/-- The contracted native column gives the signed orbit of the original Chern
class in the canonical cohomology of the marked surface. -/
theorem marked_column_boundary (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    markedSurfaceBoundary t hreg (timeHodge t ht V hV (qHodge V t markedClass)) =
      -((3 : ℕ) • cubicH2 firstOrderWeightedCubic
        (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl)) := by
  apply algebraicTrace_injective
  change differentialTrace t hreg (timeHodge t ht V hV (qHodge V t markedClass)) = _
  rw [(marked_trace t ht V hV hreg).1,
    CycleQ2LiteralMovingCurveDifferentialNonzero.differentialTrace_curveClass,
    CycleQ2LiteralMovingChernTrace.movingClass_cubic_product, map_neg]

theorem marked_column_boundary_ne_zero (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    markedSurfaceBoundary t hreg (timeHodge t ht V hV (qHodge V t markedClass)) ≠ 0 := by
  intro h
  apply (marked_trace t ht V hV hreg).2
  change algebraicTrace (markedSurfaceBoundary t hreg _) = 0
  rw [h, map_zero]

end CycleQ2MarkedColumnSpread
end
#print axioms CycleQ2MarkedColumnSpread.marked_column_boundary
#print axioms CycleQ2MarkedColumnSpread.marked_column_boundary_ne_zero
