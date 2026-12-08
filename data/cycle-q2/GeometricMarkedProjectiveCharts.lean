import Proposal.GeometricRelativeColumn
import Proposal.GeometricMarkedProjectiveChartPullback

/-! The marked trace on the inverse image of the projective chart cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2FiniteCechOrbitPullback CycleQ2FiniteCechHOne CycleQ2FiniteInjectiveCech
  CycleQ2GeometricSheafLocalIso CycleQ2InjectiveCech
local instance (Z : Scheme.{0}) : HasExt.{1} (AbSheaf Z) := HasExt.standard _
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private abbrev movedCover := cover (toThreefold V t).base CycleQ2MarkedGradientCover.patch
abbrev markedSeedCover := cover (seedToTime t V hV).base (movedCover t V)

private abbrev movedEdges := pullOne (toThreefold V t).base (qAdd V t) _
  CycleQ2MarkedColumnSpread.markedCochain
abbrev markedSeedEdges := pullOne (seedToTime t V hV).base (evaluationAdd t ht V hV) _
  (movedEdges t V)

open CycleQ2FiniteCechDescent

/-- There is no primitive for the tangent-contracted edge row on the marked seed curve. -/
theorem markedSeed_no_primitive
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ p : CycleQ2FiniteCechDescent.Zero (curveForms t) (markedSeedCover t V hV),
      ∀ i j W hi hj, res (curveForms t) hj (p j) - res (curveForms t) hi (p i) =
        edgeValue (curveForms t) (markedSeedCover t V hV) (markedSeedEdges t ht V hV) i j W hi hj := by
  rintro ⟨p, hp⟩
  have hn := (CycleQ2MarkedColumnSpread.marked_trace t ht V hV hreg).2
  change differentialTrace t hreg
    (pullH _ (evaluationAdd t ht V hV) 1 (pullH _ (qAdd V t) 1
      (cechOneClass CycleQ2MarkedGradientCover.patch CycleQ2MarkedGradientCover.cover
        CycleQ2MarkedColumnSpread.markedCochain CycleQ2MarkedColumnSpread.marked_closed))) ≠ 0 at hn
  rw [pullH_cech, pullH_cech] at hn
  exact hn ((congrArg (differentialTrace t hreg)
    (cechOneClass_eq_zero_of_primitive _ _ _ _ p hp)).trans (map_zero _))

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.markedSeed_no_primitive
