import Proposal.GeometricMarkedGraphCoefficient
import Proposal.GeometricMarkedSeedCover
import Proposal.GeometricMarkedSeedTest

/-! The signed cochain of the actual marked graph coefficients on its twelve
projective vertex opens. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldVertexMotion
open CycleQ2LiteralThreefoldCurveEvaluationRefinement CycleQ2LiteralThreefoldSurfaceTestLifts
open CycleQ2LiteralAbelJacobiQNativeSeedEvaluation CycleQ2LiteralAbelJacobiQPairSeedSections
open CycleQ2LiteralAbelJacobiEvaluationChart CycleQ2LiteralAbelJacobiEvaluationFiber
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullback
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
open CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralAbelJacobiQPairCharts
open CycleQ2LiteralAbelJacobiQEvaluatedCocycle
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem over_chart (u v : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u)
    (hv : W ≤ vertexOpen t v) :
    W ≤ (seedToTime t V hV ≫ toThreefold V t) ⁻¹ᵁ (fixedOpen (chartIndex u) ⊓ fixedOpen (chartIndex v)) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (hu.trans (vertex_le_test t V hV u)) (hv.trans (vertex_le_test t V hV v))

theorem on_chart (u : Vertex) (W : (Curve t).Opens) (hu : W ≤ vertexOpen t u) :
    W ≤ (seedChart t (chartIndex u)).opensRange :=
  hu.trans ((vertexWithin t u).trans (seedChart_opensRange t (chartIndex u)).ge)

variable (ht : AlgebraicIndependent ℚ t)
def coefficientOn (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :=
  let i := chartIndex u
  let j := chartIndex v
  let U := fixedOpen i ⊓ fixedOpen j
  let k := slot i j h
  seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W
    (over_chart t V hV u v W hu hv) (on_chart t u W hu))
    (projectedMovingCoefficient t i k ht)

set_option maxRecDepth 4096 in
theorem on_increasing_edge (u v : Vertex) (h : chartIndex u < chartIndex v) (W : (Curve t).Opens)
    (hu : W ≤ vertexOpen t u) (hv : W ≤ vertexOpen t v) :
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) u v W hu hv =
      coefficientOn t V hV ht u v h W hu hv := by
  let i := chartIndex u
  let j := chartIndex v
  let k := slot i j h
  let U := fixedOpen i ⊓ fixedOpen j
  let hW := over_chart t V hV u v W hu hv
  let hY := on_chart t u W hu
  unfold coefficientOn
  exact (nativeTest_edge t V hV ht u v W hu hv).trans
    ((evaluatedTest_native t ht i V hV j h U inf_le_left inf_le_right W hW hY).trans
      (congrArg (seedOne t i k W (withinNativePair t i V hV j h U inf_le_right W hW hY))
        (projectedMovingCoefficient_eq t i k ht).symm))

/-- The ordinary curve coefficient of the marked numerators, with signs on
reversed pairs of the twelve projective vertex opens. -/
def numeratorCochain : One (curveForms t) (vertexOpen t) := fun u v =>
  let W := vertexOpen t u ⊓ vertexOpen t v
  if h : chartIndex u < chartIndex v then coefficientOn t V hV ht u v h W inf_le_left inf_le_right
  else if h : chartIndex v < chartIndex u then -coefficientOn t V hV ht v u h W inf_le_right inf_le_left
  else 0

set_option maxRecDepth 4096 in
theorem numerator_cochain_eq : numeratorCochain t V hV ht = nativeTest t V hV ht := by
  funext u v
  let W := vertexOpen t u ⊓ vertexOpen t v
  let F := curveForms t
  let U := vertexOpen t
  let c := nativeTest t V hV ht
  have hu : W ≤ U u := inf_le_left
  have hv : W ≤ U v := inf_le_right
  have he : edgeValue F U c u v W hu hv = c u v := res_self F W _
  change _ = c u v
  rw [← he]
  dsimp only [numeratorCochain]
  by_cases h : chartIndex u < chartIndex v
  · exact (dif_pos h).trans (on_increasing_edge t V hV ht u v h W hu hv).symm
  · refine (dif_neg h).trans ?_
    by_cases h' : chartIndex v < chartIndex u
    · refine (dif_pos h').trans ?_
      have hz := oneCocycle_diagonal c (nativeTest_closed t V hV ht) u W hu
      have hs := nativeTest_closed t V hV ht u v u W hu hv hu
      change edgeValue F U c u u W hu hu = edgeValue F U c u v W hu hv + edgeValue F U c v u W hv hu at hs
      change edgeValue F U c u u W hu hu = 0 at hz
      exact (congrArg Neg.neg (on_increasing_edge t V hV ht v u h' W hv hu).symm).trans
        (eq_neg_of_add_eq_zero_left (hs.symm.trans hz)).symm
    · refine (dif_neg h').trans (Eq.trans ?_ (nativeTest_edge t V hV ht u v W hu hv).symm)
      have diagonal (a b : Fin 4) (e : a = b) (ha : W ≤ testCover t V hV a) (hb : W ≤ testCover t V hV b) :
          0 = edgeValue F (testCover t V hV) (evaluatedTest t ht V hV) a b W ha hb := by
        subst b
        exact (oneCocycle_diagonal (evaluatedTest t ht V hV) (evaluatedTest_closed t ht V hV) a W ha).symm
      exact diagonal _ _ (le_antisymm (le_of_not_gt h') (le_of_not_gt h)) _ _

end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.numerator_cochain_eq
