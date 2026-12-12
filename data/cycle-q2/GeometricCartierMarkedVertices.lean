import Proposal.GeometricCartierEndpointSections
import Proposal.GeometricMarkedProjectiveChartPullback
import Proposal.GeometricMarkedProjectiveTest
import Proposal.GeometricLiteralAbelJacobiEvaluationDerived
import Proposal.GeometricSignedResidueCech

/-! The two vertex one-forms on the original marked common cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry
open CycleQ2CartierCommonCover (Index closedOpen closedOpen_le_coordinate)
open CycleQ2ProjectiveColumnFaces (N grad φ ambient)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2CartierGermEdge (fromFixed projection_eq_evaluated)
open CycleQ2CartierEdgeDivisor (markedDivisor markedDivisor_inclusion)
open CycleQ2FirstOrderSurface (firstOrderSurfaceToSurface)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest evaluatedTest_closed evaluationAdd)
open CycleQ2LiteralAbelJacobiEvaluationFiber (seedToTime germToTime seed_germ_to_time)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold qAdd)
open CycleQ2LiteralThreefoldHodgeCech (Threefold HodgeSheaf)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2LiteralMovingResidueCurve (curveForms)
open CycleQ2InjectiveCech (Sections)
open CycleQ2GeometricSheafLocalIso (res res_comp)
open CycleQ2FiniteInjectiveCech (edgeValue)
open CycleQ2MarkedGradientCover (patch patch_le vertexOne projectiveOne)
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2IncidenceChartDerivatives (chartIndex chartIndex_ne_self)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem fixed_gradient (m : Fin N) :
    fromFixed ⁻¹ᵁ CycleQ2RelativeColumn.patch φ (grad m) = patch (movingVertex m) := by
  let v := movingVertex m
  let k := v.1.predAbove (chartIndex v.1 v.2)
  have h : indices (grad m) = (v.1,k) :=
    (congrArg indices (movingVertex_gradient m)).symm.trans (indices.apply_symm_apply _)
  change fromFixed ⁻¹ᵁ CycleQ2WeightedChartTransition.gradientOpen φ (indices (grad m)).1 (indices (grad m)).2 = _
  rw [h]
  exact CycleQ2RelativeColumn.marked_gradient_preimage v.1 k v.2 (Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2))

theorem withinGradient (i : Index) :
    curveOpen t (closedOpen i) ≤ evalOpen t V hV (patch (movingVertex i.1)) :=
  withinProjected t V hV i (CycleQ2RelativeColumn.patch φ (grad i.1)) (patch (movingVertex i.1))
    le_rfl (fixed_gradient i.1)

/-- Pull a two-form through the incidence map, evaluate its time coefficient
on the marked curve, and restrict to the indicated open. -/
def evaluateOn {P : Threefold.Opens} {U : (Curve t).Opens} (h : U ≤ evalOpen t V hV P) :
    Sections HodgeSheaf P →+ Sections (curveForms t) U :=
  CycleQ2SignedResidueCech.evaluate (curveForms t) (toThreefold V t).base (seedToTime t V hV).base
    HodgeSheaf _ (qAdd V t) (evaluationAdd t ht V hV) h

theorem evaluate_restrict {P : Threefold.Opens} {U Z : (Curve t).Opens}
    (h : U ≤ evalOpen t V hV P) (k : Z ≤ U) (s : Sections HodgeSheaf P) :
    res (curveForms t) k (evaluateOn t ht V hV h s) = evaluateOn t ht V hV (k.trans h) s :=
  res_comp _ h k _

/-- The time coefficient of the moving gradient gauge on the vertex. -/
def vertexGauge (i : Index) : Sections (curveForms t) (curveOpen t (closedOpen i)) :=
  evaluateOn t ht V hV (withinGradient t V hV i) (vertexOne (movingVertex i.1))

abbrev gaugeOn (i : Index) (W : Surface.Opens) (h : W ≤ closedOpen i) :=
  evaluateOn t ht V hV ((curveLE t h).trans (withinGradient t V hV i)) (vertexOne (movingVertex i.1))

theorem restrictGauge (i : Index) (W : Surface.Opens) (h : W ≤ closedOpen i) :
    res (curveForms t) (curveLE t h) (vertexGauge t ht V hV i) = gaugeOn t ht V hV i W h :=
  evaluate_restrict t ht V hV _ _ _

theorem evaluate_source {P Q : Threefold.Opens} {U : (Curve t).Opens}
    (k : Q ≤ P) (h : U ≤ evalOpen t V hV Q) (s : Sections HodgeSheaf P) :
    evaluateOn t ht V hV h (res HodgeSheaf k s) =
      evaluateOn t ht V hV (h.trans ((seedToTime t V hV).preimage_mono ((toThreefold V t).preimage_mono k))) s :=
  CycleQ2SignedResidueCech.evaluate_source (curveForms t) (toThreefold V t).base (seedToTime t V hV).base
    HodgeSheaf _ (qAdd V t) (evaluationAdd t ht V hV) k h s

abbrev gradientPair (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    curveOpen t W ≤ evalOpen t V hV (patch (movingVertex i.1) ⊓ patch (movingVertex j.1)) :=
  le_inf ((curveLE t hi).trans (withinGradient t V hV i)) ((curveLE t hj).trans (withinGradient t V hV j))

/-- Time evaluation of the projective two-form itself on a surface overlap. -/
def evaluatedProjective (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :=
  evaluateOn t ht V hV (gradientPair t V hV i j W hi hj) (projectiveOne (movingVertex i.1) (movingVertex j.1))

open CycleQ2LiteralThreefoldHodgeCech (hodgeCocycle)
open CycleQ2LiteralThreefoldTestEdges (nativeEdge)
open CycleQ2LiteralThreefoldTestClass (face)

theorem evaluatedProjective_eq (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    evaluatedProjective t ht V hV i j W hi hj = coordinateEdge t ht V hV i j W hi hj +
      (gaugeOn t ht V hV j W hj - gaugeOn t ht V hV i W hi) :=
  CycleQ2SignedResidueCech.evaluate_gauge_edge (curveForms t) (toThreefold V t).base (seedToTime t V hV).base
    HodgeSheaf _ (qAdd V t) (evaluationAdd t ht V hV) CycleQ2LiteralAmbientCharts.fixedOpen patch
    Prod.fst patch_le (hodgeCocycle nativeEdge face).val vertexOne projectiveOne
    CycleQ2MarkedGradientCover.projectiveOne_eq (movingVertex i.1) (movingVertex j.1) (curveOpen t W)
    (gradientPair t V hV i j W hi hj)

/-- Before adjunction, the edge sum is already the difference of the two
restricted vertex one-forms on the actual marked curve. -/
theorem signed_curve_edges (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    -evaluatedProjective t ht V hV i j W hi hj +
        testEdge t ht V hV (nativeChart i) (nativeChart j) (curveOpen t W)
          ((curveLE t hi).trans (withinNative t V hV i)) ((curveLE t hj).trans (withinNative t V hV j)) =
      res (curveForms t) (curveLE t hi) (vertexGauge t ht V hV i + vertexEndpoint t ht V hV i) -
        res (curveForms t) (curveLE t hj) (vertexGauge t ht V hV j + vertexEndpoint t ht V hV j) := by
  rw [evaluatedProjective_eq t ht V hV i j W hi hj, native_edge_change t ht V hV i j W hi hj]
  simp only [map_add, restrictGauge t ht V hV i W hi, restrictGauge t ht V hV j W hj]
  abel

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.vertexGauge
#print axioms CycleQ2CartierResidueComparison.vertexEndpoint
#print axioms CycleQ2CartierResidueComparison.signed_curve_edges
