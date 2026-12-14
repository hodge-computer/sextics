import Proposal.GeometricCartierEvaluatedProjection
import Proposal.GeometricLiteralAbelJacobiEvaluationDerived
import Proposal.GeometricSignedResidueCech

/-! The endpoint sections for the two choices of coordinate chart on the marked cover.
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
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2IncidenceChartDerivatives (chartIndex chartIndex_ne_self)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

abbrev curveOpen (W : Surface.Opens) := (curveToSurface t) ⁻¹ᵁ W
abbrev curveLE {W U : Surface.Opens} (h : W ≤ U) : curveOpen t W ≤ curveOpen t U :=
  (curveToSurface t).preimage_mono h

abbrev evalOpen (P : Threefold.Opens) :=
  (seedToTime t V hV) ⁻¹ᵁ ((toThreefold V t) ⁻¹ᵁ P)

private theorem projection_on_closed_curve {A B C D E F G : Scheme}
    (z : A ⟶ B) (s : B ⟶ C) (i : A ⟶ D) (f : D ⟶ C) (p : C ⟶ G)
    (g : D ⟶ E) (h : E ⟶ F) (k : F ⟶ G) (b : A ⟶ E)
    (hz : z ≫ s = i ≫ f) (hf : f ≫ p = (g ≫ h) ≫ k) (hi : i ≫ g = b) :
    (z ≫ s) ≫ p = (b ≫ h) ≫ k := by
  rw [hz, Category.assoc, hf, ← hi]
  simp only [Category.assoc]

private theorem seed_projection :
    (markedDivisor t ≫ signedInclusion) ≫ firstOrderSurfaceToSurface ≫ ambient =
      (seedToTime t V hV ≫ toThreefold V t) ≫ fromFixed :=
  projection_on_closed_curve (markedDivisor t) signedInclusion (seedCurveToFirstOrderCurve t)
    (CycleQ2FirstOrderCurve.firstOrderCurveToSurface t) (firstOrderSurfaceToSurface ≫ ambient)
    (germToTime t V hV) (toThreefold V t) fromFixed (seedToTime t V hV)
    (markedDivisor_inclusion t) (projection_eq_evaluated t V hV) (seed_germ_to_time t V hV)

theorem withinNative (i : Index) :
    curveOpen t (closedOpen i) ≤ testCover t V hV (nativeChart i) :=
  ((curveToSurface t).preimage_mono (closedOpen_le_coordinate i)).trans
    ((CycleQ2CartierCurveVelocity.markedDivisor_preimage_coordinate t i.2.1.2).le.trans
      (CycleQ2LiteralThreefoldVertexPoint.seed_chart_within V t hV (nativeChart i)))

abbrev testEdge := edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV)

private theorem pullback_refinement {A B C D X T Y : Scheme}
    (j : A ⟶ B) (k : B ⟶ C) (m : C ⟶ D) (n : D ⟶ X)
    (a : A ⟶ T) (b : T ⟶ Y) (c : Y ⟶ X)
    (e : (j ≫ k) ≫ m ≫ n = (a ≫ b) ≫ c)
    (Z W : B.Opens) (P : X.Opens) (Q : D.Opens)
    (hZ : Z = k ⁻¹ᵁ (m ⁻¹ᵁ (n ⁻¹ᵁ P ⊓ Q)) ⊓ W) :
    j ⁻¹ᵁ Z ≤ a ⁻¹ᵁ (b ⁻¹ᵁ (c ⁻¹ᵁ P)) :=
  (j.preimage_mono ((hZ.le.trans inf_le_left).trans (k.preimage_mono (m.preimage_mono inf_le_left)))).trans
    (congrArg (fun g : A ⟶ X => g ⁻¹ᵁ P) e).le

private theorem pullback_to_chart {A B C D X T Y : Scheme}
    (j : A ⟶ B) (k : B ⟶ C) (m : C ⟶ D) (n : D ⟶ X)
    (a : A ⟶ T) (b : T ⟶ Y) (c : Y ⟶ X)
    (e : (j ≫ k) ≫ m ≫ n = (a ≫ b) ≫ c)
    (Z W : B.Opens) (P : X.Opens) (Q : D.Opens)
    (hZ : Z = k ⁻¹ᵁ (m ⁻¹ᵁ (n ⁻¹ᵁ P ⊓ Q)) ⊓ W)
    (P' : X.Opens) (L : Y.Opens) (hp : P ≤ P') (hc : c ⁻¹ᵁ P' = L) :
    j ⁻¹ᵁ Z ≤ a ⁻¹ᵁ (b ⁻¹ᵁ L) :=
  (pullback_refinement j k m n a b c e Z W P Q hZ).trans
    (a.preimage_mono (b.preimage_mono ((c.preimage_mono hp).trans hc.le)))

theorem withinProjected (i : Index) (P : (CycleQ2GeometricHodgeThreefold.threefold φ).Opens)
    (L : Threefold.Opens) (hp : CycleQ2RelativeColumn.patch φ (grad i.1) ≤ P)
    (hc : fromFixed ⁻¹ᵁ P = L) : curveOpen t (closedOpen i) ≤ evalOpen t V hV L :=
  pullback_to_chart (curveToSurface t) signedInclusion firstOrderSurfaceToSurface ambient
    (seedToTime t V hV) (toThreefold V t) fromFixed (seed_projection t V hV)
    (closedOpen i) (CycleQ2LiteralMovingDivisorChern.pivotCover i.2)
    (CycleQ2RelativeColumn.patch φ (grad i.1))
    (CycleQ2RelativeConstantCurve.relativePivotOpen incidencePoint (CycleQ2ProjectiveColumnFaces.pivot i.1)) rfl
    P L hp hc

private theorem gradient_le_coordinate (m : Fin N) :
    CycleQ2RelativeColumn.patch φ (grad m) ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen φ (movingVertex m).1 :=
  CycleQ2WeightedChartTransition.gradientOpen_le φ (indices (grad m)).1 (indices (grad m)).2

theorem withinTest (i : Index) :
    curveOpen t (closedOpen i) ≤ testCover t V hV (movingVertex i.1).1 :=
  withinProjected t V hV i (CycleQ2GeometricHodgeThreefold.coordinateOpen φ (movingVertex i.1).1)
    (CycleQ2LiteralAmbientCharts.fixedOpen (movingVertex i.1).1) (gradient_le_coordinate i.1)
    (CycleQ2RelativeColumn.marked_chart_preimage (movingVertex i.1).1)

/-- The evaluated edge from the native test chart to the coordinate chart
of the moving gradient vertex. -/
def vertexEndpoint (i : Index) : Sections (curveForms t) (curveOpen t (closedOpen i)) :=
  CycleQ2SignedResidueCech.chartTransition (curveToSurface t).base (curveForms t)
    (testCover t V hV) (evaluatedTest t ht V hV) closedOpen nativeChart
    (fun k => (movingVertex k.1).1) (withinNative t V hV) (withinTest t V hV) i

abbrev endpointOn (i : Index) (W : Surface.Opens) (h : W ≤ closedOpen i) :=
  testEdge t ht V hV (nativeChart i) (movingVertex i.1).1 (curveOpen t W)
    ((curveLE t h).trans (withinNative t V hV i)) ((curveLE t h).trans (withinTest t V hV i))

theorem restrictEndpoint (i : Index) (W : Surface.Opens) (h : W ≤ closedOpen i) :
    res (curveForms t) (curveLE t h) (vertexEndpoint t ht V hV i) = endpointOn t ht V hV i W h :=
  res_comp _ _ _ _

abbrev coordinateEdge (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :=
  testEdge t ht V hV (movingVertex i.1).1 (movingVertex j.1).1 (curveOpen t W)
    ((curveLE t hi).trans (withinTest t V hV i)) ((curveLE t hj).trans (withinTest t V hV j))

/-- Switching both ends of the native test edge changes it by the two
endpoint sections, restricted to their actual common subopen. -/
theorem native_edge_change (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    testEdge t ht V hV (nativeChart i) (nativeChart j) (curveOpen t W)
        ((curveLE t hi).trans (withinNative t V hV i)) ((curveLE t hj).trans (withinNative t V hV j)) =
      coordinateEdge t ht V hV i j W hi hj + res (curveForms t) (curveLE t hi) (vertexEndpoint t ht V hV i) -
        res (curveForms t) (curveLE t hj) (vertexEndpoint t ht V hV j) := by
  rw [restrictEndpoint t ht V hV i W hi, restrictEndpoint t ht V hV j W hj]
  exact CycleQ2SignedResidueCech.change_charts (curveForms t) (testCover t V hV)
    (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV) (nativeChart i) (nativeChart j)
    (movingVertex i.1).1 (movingVertex j.1).1 (curveOpen t W)
    ((curveLE t hi).trans (withinNative t V hV i)) ((curveLE t hj).trans (withinNative t V hV j))
    ((curveLE t hi).trans (withinTest t V hV i)) ((curveLE t hj).trans (withinTest t V hV j))

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.native_edge_change
