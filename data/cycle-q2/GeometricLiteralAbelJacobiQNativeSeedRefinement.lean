import Proposal.GeometricLiteralAbelJacobiQPairSeed
import Proposal.GeometricLiteralAbelJacobiQPairSeedSections
import Proposal.GeometricLiteralAbelJacobiQAffineForms
import Proposal.GeometricLiteralThreefoldCurveTestBinding
import Proposal.GeometricLiteralThreefoldTestEdges
import Proposal.GeometricLiteralThreefoldPairMotion
import Proposal.GeometricLiteralThreefoldVertexMotion
import Proposal.GeometricLiteralAbelJacobiEvaluationNormalized
import Proposal.GeometricMarkedSeedTest
import Proposal.GeometricLiteralAbelJacobiQEvaluatedCocycle
import Proposal.GeometricOpenDifferentialSections
import Proposal.GeometricCurveContractionRestriction
import Proposal.GeometricLiteralThreefoldCurveEvaluationRefinement
import Proposal.GeometricLiteralThreefoldVertexPointBinding

/-!
# Tangent evaluation on the refined seed cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The same overlap point on the surface and on the moving pair

On a common open of the original seed curve, pull the normalized surface
coordinates back to its literal affine pair. Every coordinate, including
the inverse weight-one ratio, then agrees with the reduction of the
moving cylinder point.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQPairSurface

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
  CycleQ2LiteralAbelJacobiQPairCharts CycleQ2LiteralAbelJacobiQPairSeed CycleQ2LiteralAbelJacobiQAffineForms
  CycleQ2LiteralAbelJacobiQPairSeedSections
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiTimeCharts
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralThreefoldHodgeCech
  CycleQ2LiteralThreefoldOverlapAtlas CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldCurveTestBinding
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldSurfaceChartMap
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2SeedSectionSheafCurveBinding CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionComplex CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceSeedFiberCover CycleQ2GeometricAffineDifferentialSheaf
  CycleQ2LiteralThreefoldTestEdges CycleQ2ExteriorSectionNaturality

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyAlgebra familyComplexTower fixedAlgebra fixedTower reductionAlgebra fixedCurveTower
  sourceFixedAlgebra sourceFixedTower closedComplexAlgebra curveComplexOn complexOn

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) (hV : seedBasePoint ∈ V)

/-- On the same refined seed open the surface point and the literal cylinder
point determine exactly the same homomorphism on the full fixed overlap. -/
theorem surface_pair_coordinate (s : Finset Vertex) (hs : s.Nonempty) (v w : Vertex)
    (hv : v ∈ s) (hw : w ∈ s) (k : Fin 3) (h : (chartIndex v).succAbove k = chartIndex w)
    (U : Threefold.Opens) (hU : U ≤ pairOpen (chartIndex v) k)
    (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)
    (hWU : W ≤ seedProjection V t hV ⁻¹ᵁ U) (x : FixedOverlap (chartIndex v) k) :
    (pairToSeed t (chartIndex v) k).app W
        (nativeToCurve t s hs W hW (fixedOverlapPoint s v w hv hw k h x)) =
      algebraMap (APair t (chartIndex v) k)
        (AffineSections (APair t (chartIndex v) k) ((pairToSeed t (chartIndex v) k) ⁻¹ᵁ W))
        (pairMap (chartIndex v) k (toCurve t (chartIndex v)) x) := by
  let i := chartIndex v
  let j := pairToSeed t i k
  let g := seedProjection V t hV
  let y := overlapAlgebraMap i k U hU x
  rw [overlapPoint_curve V t hV s hs v w hv hw k h U hU W hW hWU]
  change j.app W (g.appLE U W hWU y) = _
  rw [j.app_eq_appLE]
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE j g U W (j ⁻¹ᵁ W) hWU le_rfl) y).trans ?_
  exact chart_appLE (overlapIso i k).symm (pairMap i k (toCurve t i)).toRingHom (j ≫ g)
    (pairToSeed_over V t hV i k) U hU (j ⁻¹ᵁ W) _ x

variable (s : Finset Vertex) (hs : s.Nonempty) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s)
  (k : Fin 3) (h : (chartIndex v).succAbove k = chartIndex w) (U : Threefold.Opens)
  (hU : U ≤ pairOpen (chartIndex v) k) (W : (Curve t).Opens)
  (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s) (hWU : W ≤ seedProjection V t hV ⁻¹ᵁ U)

include hWU hU in
/-- Equality in the ring of regular functions of the projective seed open itself. -/
theorem surface_seed_coordinate (hpair : W ≤ (pairToSeed t (chartIndex v) k).opensRange)
    (x : FixedOverlap (chartIndex v) k) :
    nativeToCurve t s hs W hW (fixedOverlapPoint s v w hv hw k h x) =
      seedRingMap t (chartIndex v) k W hpair (pairMap (chartIndex v) k (toCurve t (chartIndex v)) x) := by
  let j := pairToSeed t (chartIndex v) k
  let : IsIso (j.app W) := Scheme.Hom.isIso_app j W hpair
  apply (asIso (j.app W)).commRingCatIsoToRingEquiv.injective
  exact (surface_pair_coordinate V t hV s hs v w hv hw k h U hU W hW hWU x).trans
    (seedRingMap_self t (chartIndex v) k W hpair _).symm

include hWU hU in
/-- Both ordinary fixed-overlap forms have the same pullback to the actual projective seed open. -/
theorem surface_seed_testEdge (hpair : W ≤ (pairToSeed t (chartIndex v) k).opensRange) :
    exteriorDifferentialMap (nativeToCurve t s hs W hW) 2
      (edgeAt (chartIndex v) k (fixedOverlapPoint s v w hv hw k h)) =
    exteriorDifferentialMap (seedPointAlg t (chartIndex v) k W hpair) 2
      (edgeAt (chartIndex v) k (pairMap (chartIndex v) k (toCurve t (chartIndex v)))) := by
  rw [edgeAt_map, edgeAt_map]
  apply congrArg (edgeAt (chartIndex v) k)
  exact AlgHom.ext (surface_seed_coordinate V t hV s hs v w hv hw k h U hU W hW hWU hpair)

end CycleQ2LiteralAbelJacobiQPairSurface
end

/-!
## The localized velocity on the genuine projective seed overlap

The normalized parameter vector extends to the actual first-order chart pair. Its
values on the source threefold coordinates are the original vertex motion on
every smaller open of the projective seed curve.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQNativeSeedEvaluation

open CategoryTheory AlgebraicGeometry CycleQ2LiteralAbelJacobiQPairSeed
  CycleQ2LiteralAbelJacobiQPairSeedSections CycleQ2LiteralAbelJacobiQPairCharts
  CycleQ2LiteralThreefoldPairMotion CycleQ2LiteralThreefoldVertexMotion
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve
attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule familyAlgebra familyComplexTower fixedAlgebra fixedTower
  reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
attribute [local instance] curveComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)

abbrev overlapPointOnSeed (W : (Curve t).Opens) (hpair : W ≤ (pairToSeed t i k).opensRange) :=
  (seedPointAlg t i k W hpair).comp (pairMap i k (toCurve t i))

/-- The normalized curve motion as a derivation from the whole original
threefold overlap into regular functions on the chosen projective seed open. -/
def overlapVelocityOnSeed (W : (Curve t).Opens) (hpair : W ≤ (pairToSeed t i k).opensRange) :
    letI := (overlapPointOnSeed t i k W hpair).toRingHom.toAlgebra
    Derivation ℂ (FixedOverlap i k) (CurveRingOn t W) := by
  letI := (seedPointAlg t i k W hpair).toRingHom.toAlgebra
  letI := (overlapPointOnSeed t i k W hpair).toRingHom.toAlgebra
  letI : IsScalarTower (FixedOverlap i k) (APair t i k) (CurveRingOn t W) := IsScalarTower.of_algebraMap_eq' rfl
  exact ((Algebra.linearMap (APair t i k) (CurveRingOn t W)).restrictScalars (FixedOverlap i k)).compDer
    ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k))

/-- The velocity on the localized overlap evaluates each original chart function
at the normalized velocity used by the projective vertex. -/
theorem overlapVelocityOnSeed_source (p : Vertex) (W : (Curve t).Opens)
    (hW : W ≤ vertexOpen t p) (hpair : W ≤ (pairToSeed t p.2.succ k).opensRange) (a : T p.2.succ) :
    overlapVelocityOnSeed t ht p.2.succ k W hpair (sourceMap p.2.succ k a) =
      ambientMotion t p W hW (normalizedVelocity t p.2.succ ht) a := by
  change seedPointAlg t p.2.succ k W hpair
    (((pairVelocity t ht p.2.succ k).compAlgebraMap (FixedOverlap p.2.succ k)) (sourceMap p.2.succ k a)) = _
  rw [pair_velocity_source t p.2.succ k (normalizedVelocity t p.2.succ ht)
    (pairVelocity t ht p.2.succ k) (pairVelocity_original t ht p.2.succ k), ambientMotion_apply]
  exact seedRing_base t p.2.succ k W hpair _

end CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
end

/-!
## The evaluated test edge is the native mixed differential on the projective seed

On each common seed open in its original affine chart, the genuine
one-cocycle representing tangent evaluation of the ambient test class
is obtained by contracting the native overlap two-form with the
normalized curve motion. The resulting one-form is realized on that
open of the projective curve.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQNativeSeedEvaluation

open CategoryTheory Opposite AlgebraicGeometry CycleQ2LiteralAbelJacobiQTimeChart
  CycleQ2LiteralAbelJacobiQPairSeed CycleQ2LiteralAbelJacobiQPairSeedSections
  CycleQ2LiteralAbelJacobiQThickSection CycleQ2LiteralAbelJacobiQEvaluatedCocycle
  CycleQ2LiteralAbelJacobiQEvaluationTransport CycleQ2LiteralAbelJacobiQPairCharts
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationChart
  CycleQ2LiteralAbelJacobiEvaluationSeedForms CycleQ2LiteralAbelJacobiEvaluationAffine
  CycleQ2LiteralAbelJacobiQPullback CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldPairMotion CycleQ2CurvePairEvaluationLocalization CycleQ2CurvePairEvaluationSections
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralCylinderEvaluation CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricAffineOverlap
  CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule familyAlgebra familyComplexTower fixedAlgebra fixedTower
  reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule
attribute [local instance] curveComplexOn

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t) (i : Fin 4) (k : Fin 3)

variable (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
  (j : Fin 4) (hij : i < j) (U : Threefold.Opens) (hi : U ≤ fixedOpen i) (hj : U ≤ fixedOpen j)
  (W : (Curve t).Opens) (hWU : W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ U)
  (hchart : W ≤ (seedChart t i).opensRange)

/-- The same result in the project's ordinary-section-ring to sheaf notation. -/
theorem evaluatedTest_toSheaf :
    letI := sectionAlgebra (Curve t).sheaf (curveCoefficient t) W
    let k := slot i j hij
    let hpair := withinNativePair t i V hV j hij U hj W hWU hchart
    localValue t ht V hV i j U hi hj W hWU =
      toSheaf (Curve t).sheaf (curveCoefficient t) W
        (differentialMap (seedPointAlg t i k W hpair)
          (contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k))) :=
  (evaluatedTest_native t ht i V hV j hij U hi hj W hWU hchart).trans (seedOne_toSheaf t i _ W _ _)

theorem evaluatedTest_contract :
    let k := slot i j hij
    let hpair := withinNativePair t i V hV j hij U hj W hWU hchart
    letI := (overlapPointOnSeed t i k W hpair).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (FixedOverlap i k) (CurveRingOn t W) := IsScalarTower.of_algHom (overlapPointOnSeed t i k W hpair)
    localValue t ht V hV i j U hi hj W hWU =
      toSheaf (Curve t).sheaf (curveCoefficient t) W
        (contractRestrict (overlapVelocityOnSeed t ht i k W hpair) (nativeEdge i k)) := by
  dsimp only
  let k := slot i j hij
  let hpair := withinNativePair t i V hV j hij U hj W hWU hchart
  letI := (overlapPointOnSeed t i k W hpair).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (FixedOverlap i k) (CurveRingOn t W) := IsScalarTower.of_algHom (overlapPointOnSeed t i k W hpair)
  refine (evaluatedTest_toSheaf t ht i V hV j hij U hi hj W hWU hchart).trans ?_
  apply congrArg (toSheaf (Curve t).sheaf (curveCoefficient t) W)
  exact CycleQ2CurveContractionRestriction.contract_natural (seedPointAlg t i k W hpair) (fun _ => rfl)
    ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (overlapVelocityOnSeed t ht i k W hpair)
    (fun _ => rfl) (nativeEdge i k)

end CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
end

/-!
## The evaluated class on the twelve original surface opens

Each increasing fixed-chart edge on a native surface intersection is the
regular one-form obtained from the original parameter velocity on that open
of the projective curve. The surface coordinates give its scalar action.
-/

noncomputable section
namespace CycleQ2LiteralAbelJacobiQNativeSeedRefinement

open CategoryTheory AlgebraicGeometry CycleQ2LiteralAbelJacobiQNativeSeedEvaluation
  CycleQ2LiteralAbelJacobiQPairSurface CycleQ2LiteralAbelJacobiQPairSeed
  CycleQ2LiteralAbelJacobiQEvaluatedCocycle CycleQ2LiteralThreefoldCurveEvaluationRefinement
  CycleQ2LiteralThreefoldVertexPointBinding CycleQ2LiteralThreefoldVertexMotion
  CycleQ2LiteralThreefoldCurveTestBinding CycleQ2LiteralThreefoldCurveTestSections
  CycleQ2LiteralThreefoldSurfaceTestLifts CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldTestEdges
  CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2LiteralAbelJacobiEvaluationDerived
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueCurve
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralCylinderEvaluation CycleQ2LiteralThreefoldPairMotion
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover CycleQ2SeedSectionSheafCurveBinding
  CycleQ2GeometricSectionDifferentials CycleQ2GeometricDifferentialSheaf CycleQ2FiniteCechDescent
  CycleQ2FiniteInjectiveCech

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra curveComplexOn closedComplexAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  familyRing closedRing threefoldRing CycleQ2CurveParameterTangent.chartComplexAlgebra
  familyComplexSMul familyComplexModule familyAlgebra familyComplexTower fixedAlgebra fixedTower
  reductionAlgebra fixedCurveTower familyReductionTower
  reductionPairAlgebra reductionPairTower baseAlgebra baseTower baseATower baseBTower
  ambientThickAlgebra ambientThickTower ambientClosedAlgebra ambientClosedTower ambientPairTower
attribute [local instance 2000] Algebra.toSMul Algebra.toModule

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) (hV : seedBasePoint ∈ V)
  (s : Finset Vertex) (hs : s.Nonempty) (v w : Vertex) (hv : v ∈ s) (hw : w ∈ s)
  (hvw : chartIndex v < chartIndex w) (W : (Curve t).Opens) (hW : W ≤ (curveToSurface t) ⁻¹ᵁ closedOpen s)

private abbrev U := fixedOpen (chartIndex v) ⊓ fixedOpen (chartIndex w)

include hs hv hw hW in
private theorem within : W ≤ seedProjection V t hV ⁻¹ᵁ U v w := by
  change W ≤ (seedProjection V t hV) ⁻¹ᵁ (fixedOpen (chartIndex v) ⊓ fixedOpen (chartIndex w))
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (native_within V t hV s hs v hv W hW) (native_within V t hV s hs w hw W hW)

include hv hW in
private theorem onChart : W ≤ (seedChart t (chartIndex v)).opensRange :=
  (withinVertex t s v hv W hW).trans ((vertexWithin t v).trans (seedChart_opensRange t (chartIndex v)).ge)

abbrev onPair : W ≤ (pairToSeed t (chartIndex v) (slot (chartIndex v) (chartIndex w) hvw)).opensRange :=
  withinNativePair t (chartIndex v) V hV (chartIndex w) hvw (U v w) inf_le_right W
    (within V t hV s hs v w hv hw W hW) (onChart t s v hv W hW)

/-- The normalized pair velocity acts at the actual native surface point. -/
theorem scalarPoint :
    let k := slot (chartIndex v) (chartIndex w) hvw
    overlapPointOnSeed t (chartIndex v) k W (onPair V t hV s hs v w hv hw hvw W hW) =
      (nativeToCurve t s hs W hW).comp (fixedOverlapPoint s v w hv hw k (succAbove_slot _ _ _)) := by
  apply AlgHom.ext
  intro x
  exact (surface_seed_coordinate V t hV s hs v w hv hw _ (succAbove_slot _ _ _) (U v w)
    (by simpa only [CycleQ2LiteralAbelJacobiQPairCharts.pairOpen, succAbove_slot] using (le_rfl : U v w ≤ U v w)) W hW
    (within V t hV s hs v w hv hw W hW) (onPair V t hV s hs v w hv hw hvw W hW) x).symm

/-- On the original twelve-open refinement, the evaluated edge is the ordinary
pair differential transported to the given projective curve open. -/
theorem nativeTest_seedOne (ht : AlgebraicIndependent ℚ t) :
    let i := chartIndex v
    let k := slot i (chartIndex w) hvw
    let hpair := onPair V t hV s hs v w hv hw hvw W hW
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) v w W
        (withinVertex t s v hv W hW) (withinVertex t s w hw W hW) =
      CycleQ2LiteralAbelJacobiQPairSeedSections.seedOne t i k W hpair
        (contractRestrict ((pairVelocity t ht i k).compAlgebraMap (FixedOverlap i k)) (nativeEdge i k)) := by
  refine (nativeTest_edge t V hV ht v w W (withinVertex t s v hv W hW) (withinVertex t s w hw W hW)).trans ?_
  exact evaluatedTest_native t ht (chartIndex v) V hV (chartIndex w) hvw (U v w)
    inf_le_left inf_le_right W (within V t hV s hs v w hv hw W hW) (onChart t s v hv W hW)

theorem nativeTest_contract (ht : AlgebraicIndependent ℚ t) :
    let i := chartIndex v
    let k := slot i (chartIndex w) hvw
    let hpair := onPair V t hV s hs v w hv hw hvw W hW
    letI := (overlapPointOnSeed t i k W hpair).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (FixedOverlap i k) (CurveRingOn t W) := IsScalarTower.of_algHom (overlapPointOnSeed t i k W hpair)
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) v w W
        (withinVertex t s v hv W hW) (withinVertex t s w hw W hW) =
      toSheaf (Curve t).sheaf (curveCoefficient t) W
        (contractRestrict (overlapVelocityOnSeed t ht i k W hpair) (nativeEdge i k)) := by
  refine (nativeTest_edge t V hV ht v w W (withinVertex t s v hv W hW) (withinVertex t s w hw W hW)).trans ?_
  exact evaluatedTest_contract t ht (chartIndex v) V hV (chartIndex w) hvw (U v w)
    inf_le_left inf_le_right W (within V t hV s hs v w hv hw W hW) (onChart t s v hv W hW)

end CycleQ2LiteralAbelJacobiQNativeSeedRefinement
end
