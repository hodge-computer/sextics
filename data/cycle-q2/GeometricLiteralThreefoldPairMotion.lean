import Proposal.GeometricMarkedPairVelocity
import Proposal.GeometricLiteralAbelJacobiQPairReduction
import Proposal.GeometricLiteralThreefoldMixedLiftChange
import Proposal.GeometricLiteralThreefoldMovingVolume

/-!
# The actual first-order curve velocity on the threefold projective pair

The original velocity localizes uniquely to the true pair of first-order
and seed curve charts. Its induced ambient vector evaluates the pullback
of the native two-form there, before the moving normal is lost.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section
namespace CycleQ2LiteralThreefoldPairMotion

open MvPolynomial CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairReduction
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2ThreefoldContractionAlongMap CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralThreefoldMixedChartChange CycleQ2LiteralThreefoldMixedLiftChange
  CycleQ2ExteriorSectionNaturality CycleQ2CurveCylinderPullback

open scoped DualNumber

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower


attribute [local instance 2000] Algebra.toSMul Algebra.toModule

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

private abbrev b := B t i
private abbrev a := A t i
private abbrev u := FixedOverlap i k
private abbrev bp := BPair t i k
private abbrev ap := APair t i k
private abbrev locA := IsScalarTower.toAlgHom ℂ (a t i) (ap t i k)
private abbrev locB := IsScalarTower.toAlgHom ℂ (b t i) (bp t i k)
private abbrev closedPoint := pairMap i k (toCurve t i)
private abbrev thickPoint := pairMap i k (movingMap t i)

attribute [local instance] reductionPairAlgebra reductionPairTower baseAlgebra baseTower
  baseATower baseBTower ambientThickAlgebra ambientThickTower ambientClosedAlgebra
  ambientClosedTower ambientPairTower

/-- Actual lifted coordinates, actual first-order specialization, and the
ordinary curve one-form from the two ambient slots on the fixed pair. -/
theorem pair_mixed (w : Derivation ℂ (bp t i k) (ap t i k)) :
    contractRestrict w (edgeAt i k (thickPoint t i k)) = vertexMixed (fixedTargetMap i k)
      (normalizedLift i k (closedPoint t i k)) (canonical _ ((closedPoint t i k).comp (fixedTargetMap i k)))
      (normalizedLift_fst i k (closedPoint t i k)) (canonical_liesOver _ _) (w.compAlgebraMap (u i k)) := by
  rw [pair_contract]
  exact nativeEdge_vertexMixed i k _

/-- Every algebraically independent section has an honest parameter-one
velocity on its original first-order pair, compatible on all fixed-chart functions. -/
theorem independent_pair_velocity (ht : AlgebraicIndependent ℚ t) :
    ∃ (v : Derivation ℂ (b t i) (a t i)) (w : Derivation ℂ (bp t i k) (ap t i k)),
      w (locB t i k (algebraMap ℂ[ε] (b t i) ε)) = 1 ∧
      (∀ r : b t i, w (locB t i k r) = locA t i k (v r)) ∧
      (∀ r : T i, (w.compAlgebraMap (u i k)) (sourceMap i k r) = locA t i k (v (toFamily t i r))) := by
  have hc := CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t ht
  have hs := (CycleQ2LiteralAbelJacobiSeedLift.smooth_neighborhood_of_seed_minors t hc).1
  have := CycleQ2LiteralAbelJacobiSmoothNormal.flat_charts_of_smooth t hs i
  have := CycleQ2LiteralAbelJacobiSmoothNormal.seedChart_smooth_of_minors t hc i
  obtain ⟨v,hv,_⟩ := exists_evaluation t i
  obtain ⟨w,hw,_⟩ := existsUnique_pair_velocity t i k v
  refine ⟨v,w,?_,hw,pair_velocity_source t i k v w hw⟩
  rw [hw,hv,map_one]

end CycleQ2LiteralThreefoldPairMotion
end

#print axioms CycleQ2LiteralThreefoldPairMotion.existsUnique_pair_velocity
#print axioms CycleQ2LiteralThreefoldPairMotion.pair_mixed
#print axioms CycleQ2LiteralThreefoldPairMotion.independent_pair_velocity
