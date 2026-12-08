import Proposal.GeometricMarkedTimeEdge
import Proposal.GeometricMarkedPairVelocity
import Proposal.GeometricMarkedGraphProjection

/-! The ordinary curve coefficient of the actual moving sextic edge,
after evaluation in the marked dual-number overlap.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge

open Module KaehlerDifferential
open CycleQ2LiteralAbelJacobiContraction (contractRestrict)
open scoped TensorProduct DualNumber

open CycleQ2LiteralAbelJacobiMovingNormal (A B)
open CycleQ2LiteralAbelJacobiQPairCharts (BPair APair pairMap movingMap)
open CycleQ2LiteralAbelJacobiQPairReduction (reduce)
open CycleQ2LiteralThreefoldTestEdges (nativeEdge nativeEdge_restrict)
open CycleQ2LiteralThreefoldResidueCoordinates
open CycleQ2LiteralThreefoldPairMotion
open CycleQ2LiteralCylinderEvaluation
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation (pairVelocity)
open CycleQ2CurveCylinderPullback (pullTwo contract_pullTwo)
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedTower reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule

def specializeDual {U E : Type} [CommRing U] [CommRing E] [Algebra ℂ U] [Algebra ℂ E]
    (f : U →ₐ[ℂ] E) (e : E) (he : e * e = 0) : DualNumber U →ₐ[ℂ] E :=
  DualNumber.lift ⟨(f,e),he,fun _ => Commute.all _ _⟩

variable (t : Fin 3 → ℂ) (i : Fin 4) (k : Fin 3)

abbrev eB := algebraMap ℂ[ε] (B t i) ε
theorem eB_square : eB t i * eB t i = 0 := by
  rw [eB,← map_mul,DualNumber.eps_mul_eps,map_zero]
abbrev Pair := FixedOverlap i k
abbrev DualPair := DualNumber (Pair i k)
abbrev thickPoint := pairMap i k (movingMap t i)
abbrev epsPair := algebraMap (B t i) (BPair t i k) (eB t i)
theorem epsPair_square : epsPair t i k * epsPair t i k = 0 := by
  rw [epsPair,←map_mul,eB_square,map_zero]
def thickEvaluation := specializeDual (thickPoint t i k) (epsPair t i k) (epsPair_square t i k)

local instance thickAlgebra : Algebra (DualPair i k) (BPair t i k) :=
  (thickEvaluation t i k).toRingHom.toAlgebra
local instance thickTower : IsScalarTower ℂ (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algHom (thickEvaluation t i k)
local instance curveAlgebra : Algebra (DualPair i k) (APair t i k) :=
  ((reduce t i k).comp (thickEvaluation t i k)).toRingHom.toAlgebra
local instance curveTower : IsScalarTower ℂ (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algHom ((reduce t i k).comp (thickEvaluation t i k))
local instance reductionTower : IsScalarTower (DualPair i k) (BPair t i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq' rfl
local instance fixedThick : IsScalarTower (Pair i k) (DualPair i k) (BPair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change thickPoint t i k x = thickEvaluation t i k (TrivSqZeroExt.inl x)
    rw [thickEvaluation,specializeDual,DualNumber.lift_apply_inl]
local instance fixedCurve : IsScalarTower (Pair i k) (DualPair i k) (APair t i k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Pair i k) (BPair t i k) (APair t i k),
      IsScalarTower.algebraMap_apply (DualPair i k) (BPair t i k) (APair t i k),
      ← IsScalarTower.algebraMap_apply (Pair i k) (DualPair i k) (BPair t i k)]

abbrev testEdge := pullTwo (Pair i k) (DualPair i k) (nativeEdge i k)
abbrev velocity (ht : AlgebraicIndependent ℚ t) :=
  (pairVelocity t ht i k).compAlgebraMap (DualPair i k)

def nativeCoefficient (ht : AlgebraicIndependent ℚ t) := curveCoefficient (velocity t i k ht) (testEdge i k)

set_option maxRecDepth 4096 in
theorem edge_coefficient (ht : AlgebraicIndependent ℚ t) :
    toCurveForm (nativeCoefficient t i k ht) =
      contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) := by
  refine (coefficient_projects _ _).trans ((contract_pullTwo _ _).trans ?_)
  apply congrArg (fun v => contractRestrict v (nativeEdge i k))
  ext x
  change pairVelocity t ht i k (algebraMap (DualPair i k) (BPair t i k) (algebraMap (Pair i k) (DualPair i k) x)) =
    pairVelocity t ht i k (algebraMap (Pair i k) (BPair t i k) x)
  rw [← IsScalarTower.algebraMap_apply]

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- Extend the original scalar map on both coordinates of a dual number. -/
def timeScalar : ℂ[ε] →ₐ[ℂ] DualNumber A where
  toRingHom := dualMap (algebraMap ℂ A)
  commutes' r := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_zero (algebraMap ℂ A)

abbrev overlapTimeScalar := timeScalar (Pair i k)

abbrev fixedToDual := IsScalarTower.toAlgHom ℂ (Pair i k) (DualPair i k)

/-- The edge on the incidence base relative to sextic coefficients pulls
directly to the two-form used on the first-order ambient overlap. -/
theorem sexticEdge_dualPair :
    timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k) = testEdge i k :=
  (sexticEdge_time (overlapTimeScalar i k) i k (fixedToDual i k)).trans
    ((nativeEdge_restrict i k (fixedToDual i k)).symm.trans
      (DFunLike.congr_fun (CycleQ2LiteralThreefoldPairMotion.exterior_pullTwo
        (R := Pair i k) (S := DualPair i k)) (nativeEdge i k)))

/-- Mixed curve coefficient obtained directly on the moving time overlap. -/
def movingCoefficient (ht : AlgebraicIndependent ℚ t) :=
  curveCoefficient (velocity t i k ht)
    (timeForms (overlapTimeScalar i k) i k (fixedToDual i k) 2 (sexticEdge i k))

theorem movingCoefficient_eq (ht : AlgebraicIndependent ℚ t) :
    movingCoefficient t i k ht = nativeCoefficient t i k ht :=
  congrArg (curveCoefficient (velocity t i k ht)) (sexticEdge_dualPair i k)

/-- The marked graph coefficient projected to ordinary curve differentials. -/
abbrev projectedMovingCoefficient (ht : AlgebraicIndependent ℚ t) :=
  toCurveForm (movingCoefficient t i k ht)

theorem projectedMovingCoefficient_eq (ht : AlgebraicIndependent ℚ t) :
    projectedMovingCoefficient t i k ht =
      contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k) :=
  (congrArg (toCurveForm (R := DualPair i k) (C := APair t i k)) (movingCoefficient_eq t i k ht)).trans (edge_coefficient t i k ht)

end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.movingCoefficient_eq
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.edge_coefficient

#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.projectedMovingCoefficient_eq
