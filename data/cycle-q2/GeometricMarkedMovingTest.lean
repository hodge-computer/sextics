import Proposal.GeometricMarkedTestWeights
import Proposal.GeometricMovingOverlapAlgebra
import Proposal.GeometricGenericTimeDerivation

/-! The fixed-sextic and incidence-relative edge on the two moving chart lifts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open MvPolynomial CycleQ2IncidenceEtaleParameter CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralAbelJacobiEquations CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2LiteralThreefoldChartLift.RelativeLift (Index)
open CycleQ2GeometricSurfaceFirstOrder (dualMap)
local instance : CommRing ParameterAlgebra := inferInstance
namespace CycleQ2LiteralThreefoldKodairaSpencer
def test (i : Fin 4) : ChartPolynomial ℂ := dehomogenize i ambientTest

end CycleQ2LiteralThreefoldKodairaSpencer

open CycleQ2LiteralThreefoldKodairaSpencer (test)
namespace CycleQ2LiteralThreefoldChartLift.MarkedSpread
/-- The varying sextic equation on the original shifted incidence chart. -/
abbrev familyEquation (i : Fin 4) : ChartPolynomial ParameterAlgebra :=
  dehomogenizedEquations incidencePoint i 0

/-- This principal open uses the same Bézout coefficients that define
the native lift on the marked chart. It contains the entire seed chart. -/
def denominator (i : Fin 4) : ChartPolynomial ParameterAlgebra :=
  RelativeLift.denominator (familyEquation i) (seedF i) (bezout i).choose

/-- Coordinate ring of the varying hypersurface restricted to the marked principal open. -/
abbrev FamilyChart (i : Fin 4) :=
  RelativeTaylor.ClosedChart (familyEquation i) (seedF i) (bezout i).choose

/-- The first-order point of the varying hypersurface on the marked principal open. -/
abbrev familyTaylor (i : Fin 4) :=
  RelativeTaylor.chartTaylor (familyEquation i) (seedF i) (test i) (bezout i).choose

theorem familyTaylor_equation (i : Fin 4) :
    familyTaylor i (familyEquation i) =
      (TrivSqZeroExt.inr (1 : FamilyChart i) : TrivSqZeroExt (FamilyChart i) (FamilyChart i)) * familyTaylor i (MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test i)) :=
  RelativeTaylor.chartTaylor_equation _ _ _ _

abbrev familyBasePoint (i : Fin 4) : ChartPolynomial ParameterAlgebra →+* FamilyChart i :=
  RelativeTaylor.basePoint (familyEquation i) (seedF i) (seedWeights i)

/-- The four normalized weights on the actual marked hypersurface chart. -/
abbrev familyWeight (i : Fin 4) : Index → FamilyChart i :=
  RelativeTaylor.closedWeight (familyEquation i) (seedF i) (seedWeights i)

end CycleQ2LiteralThreefoldChartLift.MarkedSpread

open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldChartLift.MarkedSpread
namespace CycleQ2LiteralThreefoldLiftTransition.MarkedOverlap
/-- Relative normalized jet on the pivot localization of the varying marked hypersurface. -/
def coordinates (i : Fin 4) (k : Fin 3) :=
  relativeOverlapJet i k (fun a : Index => familyTaylor i (X a))

theorem coordinates_equation (i : Fin 4) (k : Fin 3) :
    aeval (coordinates i k) (familyEquation (i.succAbove k)) =
      TrivSqZeroExt.inr 1 * aeval (coordinates i k) (test (i.succAbove k)) := by
  let x := fun a : Index => familyTaylor i (X a)
  let S := PivotOverlap x k
  let g := IsScalarTower.toAlgHom ParameterAlgebra (FamilyChart i) S
  refine normalizedCoordinates_equation i k (fun a => dualMap g.toRingHom (x a))
    (IsLocalization.Away.invSelf (S := S) (x (some k)).fst) ?_
    (pointEquationF incidencePoint) ambientTest (pointEquationF_homogeneous _) test_homogeneous ?_
  · exact (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf (x (some k)).fst)
  · exact relativeTaylor_equation (familyEquation i) (test i) (familyTaylor i) g (familyTaylor_equation i)

end CycleQ2LiteralThreefoldLiftTransition.MarkedOverlap

open CycleQ2LiteralThreefoldLiftTransition
namespace CycleQ2LiteralThreefoldLiftDifference.MarkedDifference
abbrev targetIndex (i : Fin 4) (k : Fin 3) := i.succAbove k

abbrev localizedSource (i : Fin 4) (k : Fin 3) :=
  PivotOverlap (fun a : Index => familyTaylor i (X a)) k

abbrev sourceTaylor (i : Fin 4) (k : Fin 3) :=
  CommonChart.coordinateTaylor (K := ParameterAlgebra) (MarkedOverlap.coordinates i k)

abbrev testPolynomial (j : Fin 4) :=
  MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test j)

theorem source_equation (i : Fin 4) (k : Fin 3) :
    CommonChart.Deforms (sourceTaylor i k) (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k)) :=
  CommonChart.deforms_of_coordinates (MarkedOverlap.coordinates i k) (familyEquation (targetIndex i k))
    (test (targetIndex i k)) (MarkedOverlap.coordinates_equation i k)

/-- Both marked lifts are defined on this further localization of the normalized overlap. -/
abbrev Ring (i : Fin 4) (k : Fin 3) :=
  CommonChart.Common (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k)

abbrev source (i : Fin 4) (k : Fin 3) :=
  CommonChart.left (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k)

abbrev target (i : Fin 4) (k : Fin 3) :=
  CommonChart.right (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k))
    (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k) (source_equation i k)
    (familyTaylor (targetIndex i k))

/-- The signed test on this overlap, with its coefficient ring specified
so the fixed-sextic version retains the time direction. -/
def orientedTest (L : Type) [CommRing L] (i : Fin 4) (k : Fin 3) [Algebra L (Ring i k)] :
    ⋀[Ring i k]^2 (KaehlerDifferential L (Ring i k)) :=
  CommonChart.movingEdge (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k))
    (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k) (source_equation i k)
    (familyTaylor (targetIndex i k)) L (targetIndex i k) (familyWeight (targetIndex i k))

end CycleQ2LiteralThreefoldLiftDifference.MarkedDifference

namespace CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2LiteralThreefoldLiftDifference CycleQ2IncidenceTimeCurve
/-- The moving edge two-form on the common chart of the two lifts, written
in the target coordinates using the tangent difference on that overlap. -/
def familyEdge (i : Fin 4) (k : Fin 3) :
    ⋀[MarkedDifference.Ring i k]^2 (KaehlerDifferential ParameterAlgebra (MarkedDifference.Ring i k)) :=
  MarkedDifference.orientedTest ParameterAlgebra i k

/-- The same coordinate expression over the sextic coefficients. On this
base the incidence time can contribute an ordinary differential. -/
abbrev sexticOverlapAlgebra (i : Fin 4) (k : Fin 3) : Algebra SexticRing (MarkedDifference.Ring i k) :=
  ((algebraMap ParameterAlgebra (MarkedDifference.Ring i k)).comp sexticToParameter).toAlgebra

attribute [local instance] sexticOverlapAlgebra

def sexticEdge (i : Fin 4) (k : Fin 3) :
    ⋀[MarkedDifference.Ring i k]^2 (KaehlerDifferential SexticRing (MarkedDifference.Ring i k)) :=
  MarkedDifference.orientedTest SexticRing i k

end CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
