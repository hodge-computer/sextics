import Proposal.GeometricCylinderPairVelocity
import Proposal.GeometricLiteralAbelJacobiQPairReduction
import Proposal.GeometricLiteralThreefoldTestEdges
import Proposal.GeometricCurveCylinderPullback
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized


/-! Pullback of the native two-form and the normalized velocity on its original marked pair.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

noncomputable section
namespace CycleQ2LiteralThreefoldPairMotion

open MvPolynomial CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairReduction
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldTestEdges
  CycleQ2ExteriorSectionNaturality CycleQ2CurveCylinderPullback

open scoped DualNumber

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower

section Pullback
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]

theorem exterior_pullTwo :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ R S) 2 = pullTwo R S := by
  unfold exteriorDifferentialMap pullTwo
  congr 1
  apply LinearMap.ext
  exact CycleQ2EtaleExteriorMapBinding.differentialMap_algebraMap

private theorem contract_exterior {C : Type} [CommRing C] [Algebra ℂ C] [Algebra R C]
    [Algebra S C] [IsScalarTower ℂ R C] [IsScalarTower ℂ S C] [IsScalarTower R S C]
    (w : Derivation ℂ S C) (ω : ⋀[R]^2 (KaehlerDifferential ℂ R)) :
    contractRestrict w (exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ R S) 2 ω) =
      contractRestrict (w.compAlgebraMap R) ω := by
  rw [exterior_pullTwo]
  exact contract_pullTwo w ω

end Pullback

attribute [local instance 2000] Algebra.toSMul Algebra.toModule

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

private abbrev u := FixedOverlap i k
private abbrev bp := BPair t i k
private abbrev ap := APair t i k
private abbrev thickPoint := pairMap i k (movingMap t i)

attribute [local instance] reductionPairAlgebra reductionPairTower baseAlgebra baseTower
  baseATower baseBTower ambientThickAlgebra ambientThickTower ambientClosedAlgebra
  ambientClosedTower ambientPairTower

/-- Contracting the actual pullback on the moving pair is the mixed part
with its true induced normal along the original ambient projective overlap. -/
theorem pair_contract (w : Derivation ℂ (bp t i k) (ap t i k)) :
    contractRestrict w (edgeAt i k (thickPoint t i k)) =
      contractRestrict (w.compAlgebraMap (u i k)) (nativeEdge i k) := by
  rw [← nativeEdge_restrict]
  change contractRestrict w (exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (u i k) (bp t i k)) 2 _) = _
  exact contract_exterior w (nativeEdge i k)


end CycleQ2LiteralThreefoldPairMotion

namespace CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldPairMotion CycleQ2LiteralAbelJacobiQPairCharts
  CycleQ2LiteralAbelJacobiQPairReduction CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiEvaluationChart
attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)

/-- Unique restriction of the original normalized velocity to the actual thick pair. -/
def pairVelocity : Derivation ℂ (BPair t i k) (APair t i k) :=
  Classical.choose (existsUnique_pair_velocity t i k (normalizedVelocity t i ht))

theorem pairVelocity_original (b : B t i) :
    pairVelocity t ht i k (algebraMap (B t i) (BPair t i k) b) =
      algebraMap (A t i) (APair t i k) (normalizedVelocity t i ht b) :=
  (Classical.choose_spec (existsUnique_pair_velocity t i k (normalizedVelocity t i ht))).1 b

end CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
end
#print axioms CycleQ2LiteralThreefoldPairMotion.pair_contract
#print axioms CycleQ2LiteralAbelJacobiQNativeSeedEvaluation.pairVelocity_original
