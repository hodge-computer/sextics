import Proposal.GeometricLiteralAbelJacobiQEvaluationTransport
import Proposal.GeometricLiteralAbelJacobiEvaluationChart
import Proposal.GeometricLiteralAbelJacobiEvaluationGerm
import Proposal.GeometricLiteralAbelJacobiEvaluationGlobal
import Proposal.GeometricLiteralAbelJacobiQPairForms
import Proposal.GeometricLiteralAbelJacobiEvaluationDerived

/-!
# The evaluated test cocycle on affine curve charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Tangent evaluation on each original first-order curve chart

For an arbitrary two-form of the time family, first restrict to an open
of the projective seed curve under a germ coordinate chart. Its affine
one-form is the evaluation of the directly restricted two-form on the
original affine first-order chart, at the same parameter velocity.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQTimeChart

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiQEvaluationTransport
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

abbrev seedFormsMap := schemeDifferentialMap (seedChart t i) (affineCoefficient (A t i))
  (curveCoefficient t) (seedChart_coefficient t i)

abbrev local_coordinates (v : Derivation ℂ (B t i) (A t i)) :=
  evaluationOn_differential t i v

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (U : (family V t).Opens)
  (O : (firstOrderCurve t).Opens) (hO : O ≤ (germToTime t V hV) ⁻¹ᵁ U)
  (hi : O ≤ firstOrderCurveCoordinateOpen t i) (W : (Curve t).Opens)
  (hW : W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ O) (hWU : W ≤ (seedToTime t V hV) ⁻¹ᵁ U)

abbrev withinAffine : (seedChart t i) ⁻¹ᵁ W ≤ mapToChart t i ⁻¹ᵁ (firstOrderChartToCurve t i) ⁻¹ᵁ O :=
  ((seedChart t i).preimage_mono hW).trans (chart_preimage t i O).le

abbrev withinTimeAffine :
    (seedChart t i) ⁻¹ᵁ W ≤ mapToChart t i ⁻¹ᵁ (thickChart V t hV i) ⁻¹ᵁ U :=
  (withinAffine t i O W hW).trans
    ((mapToChart t i).preimage_mono ((firstOrderChartToCurve t i).preimage_mono hO))

theorem thick_restrict (v : Derivation ℂ (B t i) (A t i))
    (x : (familyTwoForms V t).val.obj (op U)) :
    onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) (withinAffine t i O W hW)
      ((evaluation v).val.app (op ((firstOrderChartToCurve t i) ⁻¹ᵁ O))
        ((germToChart t i).val.app (op O) (onSubopen (germTwoForms t) hO ((toGerm t V hV).val.app (op U) x)))) =
    onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) (withinTimeAffine t i V hV U O hO W hW)
      ((evaluation v).val.app (op ((thickChart V t hV i) ⁻¹ᵁ U)) ((toThickTwoForms V t hV i).val.app (op U) x)) := by
  let z := (toGerm t V hV).val.app (op U) x
  let p : (Spec (CommRingCat.of (A t i))).Modules := affineDifferentialSheaf (A t i)
  let b : (Spec (CommRingCat.of (B t i))).Modules := thickTwoForms t i
  let hB := (firstOrderChartToCurve t i).preimage_mono hO
  let ω := (toThickTwoForms V t hV i).val.app (op U) x
  have hc := PresheafOfModules.naturality_apply (germToChart t i).val (homOfLE hO).op z
  have hω := hc.trans (congrArg (onSubopen b hB) (toChart_apply t V hV i U x).symm)
  have hv := congrArg ((evaluation v).val.app (op ((firstOrderChartToCurve t i) ⁻¹ᵁ O))) hω
  have he := hv.trans (evaluation_restrict v (homOfLE hB) ω)
  refine (congrArg (onSubopen p (withinAffine t i O W hW)) he).trans ?_
  exact onSubopen_trans p (withinAffine t i O W hW) ((mapToChart t i).preimage_mono hB) _

abbrev raw_restrict (v : Derivation ℂ (B t i) (A t i)) (y : (germTwoForms t).val.obj (op O)) :=
  let p : (Spec (CommRingCat.of (A t i))).Modules := affineDifferentialSheaf (A t i)
  let hA := (seedChart t i).preimage_mono hW
  (congrArg (onSubopen p hA) (rawEvaluation_apply t i v O y)).trans
    (onSubopen_congr (seedChart_to_germ t i).symm p O _ (withinAffine t i O W hW) hA _)

private abbrev coordinates_on_chart (v : Derivation ℂ (B t i) (A t i)) (y : (germTwoForms t).val.obj (op O)) :=
  (evaluationOn_differential_restrict t i v O hi W hW y).trans (raw_restrict t i O W hW v y)

/-- Evaluate in the original weight-one chart and further restrict on the central curve. -/
abbrev localEvaluation_coordinates (v : Derivation ℂ (B t i) (A t i))
    (x : (familyTwoForms V t).val.obj (op U)) :=
  (coordinates_on_chart t i O hi W hW v (onSubopen (germTwoForms t) hO ((toGerm t V hV).val.app (op U) x))).trans
    (thick_restrict t i V hV U O hO W hW v x)

end CycleQ2LiteralAbelJacobiQTimeChart
end

/-!
## The projective time evaluation on the original affine seed charts

For an arbitrary two-form of the time family, first restrict to an open
of the projective seed curve under a germ coordinate chart. Its affine
one-form is the evaluation of the directly restricted two-form on the
original affine first-order chart, at the normalized parameter velocity.
-/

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

/-!
## The actual evaluated test cocycle on a central affine chart

On every common subopen of an increasing edge of the native cover the
evaluated test class restricts to the normalized parameter contraction
of the original time-family section on the affine curve chart.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQEvaluatedCocycle

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2LiteralAbelJacobiQTimeChart CycleQ2LiteralAbelJacobiQPairForms CycleQ2LiteralAbelJacobiQEvaluationTransport
  CycleQ2LiteralAbelJacobiEvaluationGlobal CycleQ2LiteralAbelJacobiEvaluationDerived
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationGerm
  CycleQ2LiteralAbelJacobiEvaluationAffine CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationRestriction CycleQ2LiteralAbelJacobiTimeCharts CycleQ2LiteralAbelJacobiTimeFamily
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralAbelJacobiQTest
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2FiniteCechOrbitPullback CycleQ2FiniteInjectiveCech
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralCylinderEvaluation CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule reductionAlgebra familyReductionTower

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (i j : Fin 4) (U : Threefold.Opens) (hi : U ≤ fixedOpen i) (hj : U ≤ fixedOpen j)
  (W : (Curve t).Opens) (hWU : W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ U)

abbrev localValue :=
  edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) i j W
    (fun _ hx => hi (hWU hx)) (fun _ hx => hj (hWU hx))

theorem localValue_eq :
    localValue t ht V hV i j U hi hj W hWU =
      onSubopen (curveDifferentials t) hWU
        ((timeEvaluation t ht V hV).val.app (op ((toThreefold V t) ⁻¹ᵁ U)) (testEdgeValue V t i j U hi hj)) :=
  edgeValue_pullOne (seedToTime t V hV).base (evaluationAdd t ht V hV)
    (cover (toThreefold V t).base fixedOpen) (testCocycle V t) i j hWU
    ((toThreefold V t).preimage_mono hi) ((toThreefold V t).preimage_mono hj)

abbrev commonGerm :=
  (germToTime t V hV) ⁻¹ᵁ (toThreefold V t) ⁻¹ᵁ U ⊓ firstOrderCurveCoordinateOpen t i

variable (hchart : W ≤ (seedChart t i).opensRange)

include hWU hchart in
theorem withinGerm : W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ commonGerm t V hV i U := by
  change W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ
    ((germToTime t V hV) ⁻¹ᵁ (toThreefold V t) ⁻¹ᵁ U ⊓ firstOrderCurveCoordinateOpen t i)
  rw [Scheme.Hom.preimage_inf, germ_preimage_coordinate t i, ← seedChart_opensRange t i]
  refine le_inf ?_ hchart
  exact hWU.trans (congrArg (fun q => q ⁻¹ᵁ ((toThreefold V t) ⁻¹ᵁ U)) (seed_germ_to_time t V hV)).ge

abbrev chartDomain := withinTimeAffine t i V hV ((toThreefold V t) ⁻¹ᵁ U) (commonGerm t V hV i U)
  inf_le_left W (withinGerm t V hV i U W hWU hchart)

theorem evaluatedTest_coordinates :
    (seedFormsMap t i).val.app (op W) (localValue t ht V hV i j U hi hj W hWU) =
      onSubopen (X := Spec (CommRingCat.of (A t i))) (affineDifferentialSheaf (A t i)) (chartDomain t V hV i U W hWU hchart)
        ((evaluation (normalizedVelocity t i ht)).val.app
          (op ((thickChart V t hV i) ⁻¹ᵁ (toThreefold V t) ⁻¹ᵁ U))
          ((toThickTwoForms V t hV i).val.app (op ((toThreefold V t) ⁻¹ᵁ U)) (testEdgeValue V t i j U hi hj))) := by
  refine (congrArg ((seedFormsMap t i).val.app (op W)) (localValue_eq t ht V hV i j U hi hj W hWU)).trans ?_
  exact timeEvaluation_coordinates t ht i V hV ((toThreefold V t) ⁻¹ᵁ U) (commonGerm t V hV i U)
    inf_le_left inf_le_right W (withinGerm t V hV i U W hWU hchart) hWU _

end CycleQ2LiteralAbelJacobiQEvaluatedCocycle
end
