import Proposal.GeometricLiteralAbelJacobiEvaluationChartFormula
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity

/-!
# The tangent evaluation of an exact wedge on the original seed curve

After computing on an affine chart, the one-form on the curve is the
alternating contraction by the time derivative on the actual section
rings. This formula holds on every subopen of that chart.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralAbelJacobiEvaluationFormula

open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricDifferentialSheaf
  CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationChartFormula
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiEvaluationWedge
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame

attribute [local instance] CycleQ2LiteralAbelJacobiEvaluationChart.curveSectionModule
  CycleQ2LiteralAbelJacobiEvaluationChart.affineImageSectionModule
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.closedRing
  CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2CurveParameterTangent.chartComplexAlgebra
  CycleQ2LiteralCylinderEvaluation.familyComplexSMul
  CycleQ2LiteralCylinderEvaluation.familyComplexModule
  CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2LiteralCylinderEvaluation.familyReductionTower

variable (t : Fin 3 → ℂ) (i : Fin 4) (v : Derivation ℂ (B t i) (A t i))

private abbrev alternatingContraction (W : (firstOrderCurve t).Opens)
    (hW : W ≤ firstOrderCurveCoordinateOpen t i) (a : Fin 2 → Γ(firstOrderCurve t,W)) :=
  recoverSeedAlternating t i v W hW (exactWedge _ (germCoefficient t) W a)
    (onOpen t i v W hW (a 0)) (onOpen t i v W hW (a 1))
    ((seedCurveToFirstOrderCurve t).app W (a 0)) ((seedCurveToFirstOrderCurve t).app W (a 1))
    (seedChart_app_onOpen t i v W hW (a 0)) (seedChart_app_onOpen t i v W hW (a 1))
    (rawEvaluation_exact t i v W a)

/-- The chart evaluation on an exact wedge is the alternating contraction of
the two pulled-back functions with the actual time velocity on this open. -/
theorem evaluation_exact (W : (firstOrderCurve t).Opens) (hW : W ≤ firstOrderCurveCoordinateOpen t i)
    (a : Fin 2 → Γ(firstOrderCurve t,W)) : type_of% (alternatingContraction t i v W hW a) :=
  alternatingContraction t i v W hW a

end CycleQ2LiteralAbelJacobiEvaluationFormula
end

#print axioms CycleQ2LiteralAbelJacobiEvaluationFormula.evaluation_exact
