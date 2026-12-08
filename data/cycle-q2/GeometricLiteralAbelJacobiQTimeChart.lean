import Proposal.GeometricLiteralAbelJacobiQTimeChartLocal
import Proposal.GeometricLiteralAbelJacobiEvaluationGlobal

/-!
# The projective time evaluation on the original affine seed charts

For an arbitrary two-form of the time family, first restrict to an open
of the projective seed curve under a germ coordinate chart. Its affine
one-form is the evaluation of the directly restricted two-form on the
original affine first-order chart, at the normalized parameter velocity.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralAbelJacobiQTimeChart

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiQEvaluationTransport CycleQ2LiteralAbelJacobiEvaluationGlobal
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationGerm
  CycleQ2LiteralAbelJacobiEvaluationAffine CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationChartTransport CycleQ2LiteralAbelJacobiEvaluationSeedForms
  CycleQ2LiteralAbelJacobiEvaluationRestriction CycleQ2LiteralAbelJacobiTimeCharts
  CycleQ2LiteralAbelJacobiTimeFamily CycleQ2LiteralAbelJacobiQPullback
  CycleQ2GeometricSchemeDifferentialMap CycleQ2GeometricAffineDifferentialSheaf
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule reductionAlgebra familyReductionTower

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4)

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (U : (family V t).Opens)
  (O : (firstOrderCurve t).Opens) (hO : O ≤ (germToTime t V hV) ⁻¹ᵁ U)
  (hi : O ≤ firstOrderCurveCoordinateOpen t i) (W : (Curve t).Opens)
  (hW : W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ O) (hWU : W ≤ (seedToTime t V hV) ⁻¹ᵁ U)

private abbrev time_on_germ (x : (familyTwoForms V t).val.obj (op U)) :=
  congrArg ((seedFormsMap t i).val.app (op W))
    (alongSquare_restrict (X := Curve t) (G := firstOrderCurve t) (Y := family V t)
      (M := familyTwoForms V t) (N := germTwoForms t) (P := curveDifferentials t) (seedCurveToFirstOrderCurve t) (germToTime t V hV)
      (seedToTime t V hV) (seed_germ_to_time t V hV) (toGerm t V hV) (germEvaluation t ht) U O hO W hW hWU x)

private abbrev chart_coordinates (y : (germTwoForms t).val.obj (op O)) :=
  (globalEvaluation_differential_restrict t i (normalizedVelocity t i ht) (germEvaluation t ht)
    (onChart t ht i) rfl O hi W hW y (germEvaluation_on t ht i O hi y)).trans
      (raw_restrict t i O W hW (normalizedVelocity t i ht) y)

private abbrev germ_to_affine (x : (familyTwoForms V t).val.obj (op U)) :=
  (chart_coordinates t ht i O hi W hW (onSubopen (X := firstOrderCurve t) (germTwoForms t) hO ((toGerm t V hV).val.app (op U) x))).trans
    (thick_restrict t i V hV U O hO W hW (normalizedVelocity t i ht) x)

/-- Restrict the projective time evaluation to the original affine chart and
contract its two-form with the normalized velocity there. -/
abbrev timeEvaluation_coordinates (x : (familyTwoForms V t).val.obj (op U)) :=
  (time_on_germ t ht i V hV U O hO W hW hWU x).trans
    (germ_to_affine t ht i V hV U O hO hi W hW x)

end CycleQ2LiteralAbelJacobiQTimeChart
end

#print axioms CycleQ2LiteralAbelJacobiQTimeChart.timeEvaluation_coordinates
