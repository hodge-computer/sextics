import Proposal.GeometricLiteralThreefoldLiftTransition
import Proposal.GeometricLiteralAbelJacobiQAffineForms
import Proposal.GeometricLiteralAbelJacobiQChart
import Proposal.GeometricLiteralAbelJacobiEvaluationVelocity
import Proposal.GeometricLiteralThreefoldVertexPoint

/-!
# Reduction of first-order chart overlaps to the central curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Fixed-overlap coordinates on a common open of the actual infinitesimal curve

The pullback of the fixed overlap ring goes to the functions on the given
first-order open. In each of the two ambient charts, evaluating its functions
recovers the actual moving equation map, including the weighted transition.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldGermCoordinates

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
  CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiEvaluationFiber
  CycleQ2LiteralAbelJacobiEvaluationVelocity CycleQ2LiteralAbelJacobiQPullback
  CycleQ2LiteralAbelJacobiQAffineForms CycleQ2LiteralAbelJacobiTimeCharts
  CycleQ2LiteralAbelJacobiQChart CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralCylinderEvaluation
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineDifferentialSheaf

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing threefoldRing closedRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower sourceFixedAlgebra sourceFixedTower germAlgebra complexOn

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

abbrev germProjection := germToTime t V hV ≫ toThreefold V t

theorem germProjection_overComplex : germProjection t V hV ≫ structureMap = germStructure t :=
  (Category.assoc _ _ _).trans ((congrArg (germToTime t V hV ≫ ·) (toThreefold_overComplex V t)).trans
    (germToTime_overComplex t V hV))

theorem chart_square (i : Fin 4) : firstOrderChartToCurve t i ≫ germProjection t V hV =
    Spec.map (CommRingCat.ofHom (toFamily t i)) ≫ chartInclusion i := by
  simpa only [thickChart, germToTime, germProjection, toThreefold, Category.assoc] using
    thickChart_toSmoothThreefold V t hV i

theorem within_chart (i : Fin 4) : firstOrderCurveCoordinateOpen t i ≤
    germProjection t V hV ⁻¹ᵁ fixedOpen i := by
  intro x hx
  obtain ⟨y,rfl⟩ := hx
  change (firstOrderChartToCurve t i ≫ germProjection t V hV) y ∈ fixedOpen i
  rw [chart_square]
  exact ((fixedChart i).hom (Spec.map (CommRingCat.ofHom (toFamily t i)) y)).property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pull_chart (i : Fin 4) (U : Threefold.Opens) (hU : U ≤ fixedOpen i)
    (G : (firstOrderCurve t).Opens) (hG : G ≤ germProjection t V hV ⁻¹ᵁ U) (a : T i) :
    (firstOrderChartToCurve t i).app G
      ((germProjection t V hV).appLE U G hG (chartAlgebraMap i U hU a)) =
      algebraMap (B t i) (AffineSections (B t i) ((firstOrderChartToCurve t i) ⁻¹ᵁ G)) (toFamily t i a) := by
  let j := firstOrderChartToCurve t i
  let g := germProjection t V hV
  let y := chartAlgebraMap i U hU a
  change j.app G (g.appLE U G hG y) = _
  rw [j.app_eq_appLE]
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE j g U G (j ⁻¹ᵁ G) hG le_rfl) y).trans ?_
  exact chart_appLE (fixedChart i).symm (toFamily t i) (j ≫ g) (chart_square t V hV i) U hU _ _ a

variable (i : Fin 4) (k : Fin 3) (G : (firstOrderCurve t).Opens)
  (hi : G ≤ firstOrderCurveCoordinateOpen t i) (hj : G ≤ firstOrderCurveCoordinateOpen t (i.succAbove k))

abbrev overlapOpen := fixedOpen i ⊓ fixedOpen (i.succAbove k)

include hi hj in
theorem within_overlap : G ≤ germProjection t V hV ⁻¹ᵁ overlapOpen i k :=
  le_inf (hi.trans (within_chart t V hV i)) (hj.trans (within_chart t V hV _))

/-- Both ambient charts are evaluated by this one geometric homomorphism. -/
def overlapHom : FixedOverlap i k →ₐ[ℂ] GermRing t G where
  toRingHom := ((germProjection t V hV).appLE _ G (within_overlap t V hV i k G hi hj)).hom.comp
    (overlapAlgebraMap i k (overlapOpen i k) le_rfl).toRingHom
  commutes' c := by
    let g := germProjection t V hV
    let U := overlapOpen i k
    let h := within_overlap t V hV i k G hi hj
    change g.appLE U G h (overlapAlgebraMap i k U le_rfl (algebraMap ℂ _ c)) = _
    rw [(overlapAlgebraMap i k U le_rfl).commutes]
    change (firstOrderCurve t).presheaf.map (homOfLE h).op
      (g.app U (coefficientOn Threefold.sheaf (schemeCoefficient structureMap) U c)) = _
    rw [coefficientOn_app, germProjection_overComplex]
    exact CycleQ2GeometricTwistedDifferential.coefficientOn_restrict (firstOrderCurve t).sheaf (germCoefficient t) h c

theorem source (a : T i) :
    (firstOrderChartToCurve t i).app G (overlapHom t V hV i k G hi hj (sourceMap i k a)) =
      algebraMap (B t i) (AffineSections (B t i) ((firstOrderChartToCurve t i) ⁻¹ᵁ G)) (toFamily t i a) := by
  let U := overlapOpen i k
  change (firstOrderChartToCurve t i).app G ((germProjection t V hV).appLE U G _
    (((overlapAlgebraMap i k U le_rfl).comp (sourceMap i k)) a)) = _
  rw [overlapAlgebraMap_source]
  exact pull_chart t V hV i U inf_le_left G _ a

theorem target (a : T (i.succAbove k)) :
    (firstOrderChartToCurve t (i.succAbove k)).app G (overlapHom t V hV i k G hi hj (fixedTargetMap i k a)) =
      algebraMap (B t (i.succAbove k)) (AffineSections (B t (i.succAbove k))
        ((firstOrderChartToCurve t (i.succAbove k)) ⁻¹ᵁ G)) (toFamily t (i.succAbove k) a) := by
  let U := overlapOpen i k
  change (firstOrderChartToCurve t (i.succAbove k)).app G ((germProjection t V hV).appLE U G _
    (((overlapAlgebraMap i k U le_rfl).comp (fixedTargetMap i k)) a)) = _
  rw [overlapAlgebraMap_target]
  exact pull_chart t V hV _ U inf_le_right G _ a

end CycleQ2LiteralThreefoldGermCoordinates
end

end

/-!
## Reduction of the common first-order overlap to the original central curve

Reducing the moving coefficient homomorphism is the pullback by the
original cylinder projection on the central curve. In either chart its
coordinates are exactly those used by the native moving velocity.
-/

section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace CycleQ2LiteralThreefoldGermReduction

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial
  CycleQ2LiteralThreefoldGermCoordinates CycleQ2LiteralThreefoldVertexPoint
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationVelocity
  CycleQ2LiteralThreefoldVertexMotion CycleQ2LiteralAbelJacobiQPullback
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralProjectiveIntersections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurveSeedFiber
  CycleQ2GeometricAffineChartSections CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2LiteralThreefoldCurveTestSections

attribute [local instance] sourceFixedAlgebra sourceFixedTower germAlgebra seedSectionAlgebra reductionOn complexOn

private theorem appLE_coincide {X Y : Scheme.{0}} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens)
    (W : X.Opens) (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) : f.appLE U W hf = g.appLE U W hg := by subst g; rfl

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (i : Fin 4) (k : Fin 3) (G : (firstOrderCurve t).Opens)
  (hi : G ≤ firstOrderCurveCoordinateOpen t i) (hj : G ≤ firstOrderCurveCoordinateOpen t (i.succAbove k))

private abbrev Z := seedCurveToFirstOrderCurve t ⁻¹ᵁ G
abbrev seedProjection := seedToTime t V hV ≫ toThreefold V t

theorem projection_eq : seedCurveToFirstOrderCurve t ≫ germProjection t V hV = seedProjection t V hV :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toThreefold V t) (seed_germ_to_time t V hV))

include hi hj in
theorem seed_within : Z t G ≤ seedProjection t V hV ⁻¹ᵁ overlapOpen i k := by
  rw [← projection_eq]
  exact (seedCurveToFirstOrderCurve t).preimage_mono (within_overlap t V hV i k G hi hj)

theorem reduce (x : FixedOverlap i k) :
    (seedCurveToFirstOrderCurve t).app G (overlapHom t V hV i k G hi hj x) =
    (seedProjection t V hV).appLE (overlapOpen i k) (Z t G) (seed_within t V hV i k G hi hj)
      (overlapAlgebraMap i k (overlapOpen i k) le_rfl x) := by
  let j := seedCurveToFirstOrderCurve t
  let g := germProjection t V hV
  let U := overlapOpen i k
  let r := overlapAlgebraMap i k U le_rfl x
  let h := within_overlap t V hV i k G hi hj
  change j.app G (g.appLE U G h r) = _
  rw [j.app_eq_appLE]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE j g U G (j ⁻¹ᵁ G) h le_rfl) r).trans
    (ConcreteCategory.congr_hom (appLE_coincide (projection_eq t V hV) U (Z t G) _ _) r)

theorem source_chart (p : Vertex) (hp : i = p.2.succ) (hW : Z t G ≤ vertexOpen t p)
    (b : MvPolynomial (Option (Fin 3)) ℂ) :
    (seedCurveToFirstOrderCurve t).app G (overlapHom t V hV i k G hi hj (sourceMap i k (q i b))) =
      ambientPoint t p (Z t G) hW (q p.2.succ b) := by
  subst i
  let U := overlapOpen p.2.succ k
  refine (reduce t V hV _ k G hi hj _).trans ?_
  change (seedProjection t V hV).appLE U _ _
    (((overlapAlgebraMap p.2.succ k U le_rfl).comp (sourceMap p.2.succ k)) _) = _
  rw [overlapAlgebraMap_source]
  exact (ambientPoint_on_subopen V t hV p U inf_le_left _ hW _ _).symm

theorem target_chart (p : Vertex) (hp : i.succAbove k = p.2.succ) (hW : Z t G ≤ vertexOpen t p)
    (b : MvPolynomial (Option (Fin 3)) ℂ) :
    (seedCurveToFirstOrderCurve t).app G (overlapHom t V hV i k G hi hj (fixedTargetMap i k (q (i.succAbove k) b))) =
      ambientPoint t p (Z t G) hW (q p.2.succ b) := by
  let U := overlapOpen i k
  have hU : U ≤ fixedOpen p.2.succ := hp ▸ (show U ≤ fixedOpen (i.succAbove k) from inf_le_right)
  refine (reduce t V hV _ k G hi hj _).trans ?_
  change (seedProjection t V hV).appLE U _ _
    (((overlapAlgebraMap i k U le_rfl).comp (fixedTargetMap i k)) _) = _
  rw [overlapAlgebraMap_target]
  have z {j l : Fin 4} (eq : j = l) (a : U ≤ fixedOpen j) (c : U ≤ fixedOpen l) :
      chartAlgebraMap j U a (q j b) = chartAlgebraMap l U c (q l b) := by subst l; rfl
  exact (congrArg ((seedProjection t V hV).appLE U _ _) (z hp inf_le_right hU)).trans
    (ambientPoint_on_subopen V t hV p U hU _ hW _ _).symm

end CycleQ2LiteralThreefoldGermReduction
end

end
