import Proposal.GeometricMarkedGraphCochain
import Proposal.GeometricCartierNativeResidueVertices

/-! The graph-numerator cochain in the actual marked residue quotient and
its signed comparison with the evaluated projective edge.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCommonCover
open CategoryTheory AlgebraicGeometry
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2LiteralNativeGaugeSections
open CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldCurveEvaluationRefinement
open CycleQ2LiteralThreefoldSurfaceTestLifts (chartIndex)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2InjectiveCech (Sections)
open CycleQ2CechTwoToDerived (app)
open CycleQ2FiniteInjectiveCech (edgeValue)
open CycleQ2MarkedGysinNumerator.ProjectiveEdge (numeratorCochain numerator_cochain_eq)
open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest)
private abbrev S := CycleQ2LiteralNativeDifferentialSections.Surface
private abbrev original (i : Index) := i.2.1
private theorem withinNative (i : Index) : closedOpen i ≤ cover (original i) :=
  inf_le_right.trans inf_le_left
variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
private abbrev curveSub {U W : S.Opens} (h : W ≤ U) := (curveToSurface t).preimage_mono h
private abbrev curveWithin (i : Index) (W : S.Opens) (hi : W ≤ closedOpen i) :=
  (curveSub t (hi.trans (withinNative i))).trans (vertex_le_test t V hV (original i))

/-- The coefficient obtained directly from the moving graph numerator, with adjunction
taken on the actual closed surface overlap. -/
def graphOn (a b : CycleQ2LiteralProjectiveIntersections.Vertex) (W : S.Opens)
    (ha : W ≤ cover a) (hb : W ≤ cover b) : Sections (residueComplex t).X₃ W :=
  app (curveResidue t reg) W (edgeValue (curveForms t) (vertexOpen t) (numeratorCochain t V hV ht)
    a b ((curveToSurface t) ⁻¹ᵁ W) (curveSub t ha) (curveSub t hb))

/-- Adjunction of the computed native graph numerator on the common cover. -/
def graphResidue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    Sections (residueComplex t).X₃ W :=
  graphOn t reg ht V hV (original i) (original j) W (hi.trans (withinNative i)) (hj.trans (withinNative j))

/-- On the marked vertex opens the original graph numerator has the native test residue. -/
theorem graphResidue_vertex (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj = app (curveResidue t reg) W
      (edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) (original i) (original j) ((curveToSurface t) ⁻¹ᵁ W)
        (curveSub t (hi.trans (withinNative i))) (curveSub t (hj.trans (withinNative j)))) :=
  congrArg (app (curveResidue t reg) W) (congrArg (fun c => edgeValue (curveForms t) (vertexOpen t) c
    (original i) (original j) ((curveToSurface t) ⁻¹ᵁ W) (curveSub t (hi.trans (withinNative i)))
      (curveSub t (hj.trans (withinNative j)))) (numerator_cochain_eq t V hV ht))

/-- The edge obtained from the graph numerator, in the evaluated native test
charts on this surface overlap. -/
theorem graphResidue_native (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj = app (curveResidue t reg) W
      (edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) (chartIndex (original i))
        (chartIndex (original j)) ((curveToSurface t) ⁻¹ᵁ W) (curveWithin t V hV i W hi) (curveWithin t V hV j W hj)) := by
  let Z := (curveToSurface t) ⁻¹ᵁ W
  let hu := curveSub t (hi.trans (withinNative i))
  let hv := curveSub t (hj.trans (withinNative j))
  exact (graphResidue_vertex t reg ht V hV i j W hi hj).trans (congrArg (app (curveResidue t reg) W)
    (nativeTest_edge t V hV ht (original i) (original j) Z hu hv))

open CycleQ2LiteralMovingDivisorChern (pivotCover)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)

private theorem mixed_bound {M N L : Type} [SemilatticeInf L] (A : M → L) (B : N → L) (U : M × N → L)
    (e : ∀ i, U i = A i.1 ⊓ B i.2) (i j : M × N) (W : L) (hi : W ≤ U i) (hj : W ≤ U j) : W ≤ U (i.1, j.2) :=
  (le_inf ((hi.trans (e i).le).trans inf_le_left) ((hj.trans (e j).le).trans inf_le_right)).trans (e (i.1, j.2)).ge

private theorem within_mixed (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    W ≤ closedOpen (i.1, j.2) :=
  mixed_bound (fun m => signedInclusion ⁻¹ᵁ markedAtlas m) pivotCover closedOpen
    CycleQ2CartierCommonCover.closedOpen.eq_def i j W hi hj

private theorem graph_same_native (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i)
    (hj : W ≤ closedOpen j) (hk : W ≤ closedOpen (i.1, j.2)) :
    graphResidue t reg ht V hV i (i.1, j.2) W hi hk = graphResidue t reg ht V hV i j W hi hj :=
  (CycleQ2CartierCommonCover.graphResidue.eq_def t reg ht V hV i (i.1, j.2) W hi hk).trans
    (CycleQ2CartierCommonCover.graphResidue.eq_def t reg ht V hV i j W hi hj).symm

/-- Keep the native endpoints and replace the second moving chart by the first.
The graph residue has the same value on the same open. -/
theorem same_moving_of_graph_nonzero (h : ∃ i j W hi hj, graphResidue t reg ht V hV i j W hi hj ≠ 0) :
    ∃ (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j),
      i.1 = j.1 ∧ graphResidue t reg ht V hV i j W hi hj ≠ 0 := by
  obtain ⟨i, j, W, hi, hj, hn⟩ := h
  let hk := within_mixed i j W hi hj
  exact ⟨i, (i.1, j.2), W, hi, hk, rfl, fun hz => hn ((graph_same_native t reg ht V hV i j W hi hj hk).symm.trans hz)⟩

end CycleQ2CartierCommonCover

namespace CycleQ2CartierResidueComparison
open CycleQ2CartierCommonCover (Index closedOpen graphResidue)
open CycleQ2LiteralMovingResidueCurve (curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2FiniteInjectiveCech (One)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionAffineInjective (ChartRegular)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) (reg : ∀ i, ChartRegular t i)

/-- Adjunction of the negative time-evaluated projective edge plus the signed graph
is the first vertex section minus the second on every common subopen. -/
theorem evaluatedProjective_add_graph (i j : Index) (W : Surface.Opens)
    (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    (show CycleQ2InjectiveCech.Sections (residueComplex t).X₃ W from
      -app (curveResidue t reg) W (evaluatedProjective t ht V hV i j W hi hj)) +
        graphResidue t reg ht V hV i j W hi hj =
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) -
        res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) := by
  rw [CycleQ2CartierCommonCover.graphResidue_native]
  exact evaluated_native_sum t ht V hV reg i j W hi hj

/-- The graph numerator as a one-cochain on the common surface cover. -/
def signedGraphResidue : One (residueComplex t).X₃ closedOpen :=
  fun i j => graphResidue t reg ht V hV i j _ inf_le_left inf_le_right

theorem graphResidue_eq_signedNative : signedGraphResidue t ht V hV reg = signedNativeResidue t ht V hV reg := by
  funext i j
  exact CycleQ2CartierCommonCover.graphResidue_native t reg ht V hV i j _ inf_le_left inf_le_right

/-- The sum of the moving and signed graph residues is the Čech differential
of the surface zero-cochain with entries minus the adjunction of the two vertex forms. -/
theorem signedResidue_coboundary :
    movingResidue t ht V hV reg + signedGraphResidue t ht V hV reg =
      CycleQ2MarkedHodgeGauge.correction closedOpen (residuePrimitive t ht V hV reg) :=
  (congrArg (fun g => movingResidue t ht V hV reg + g) (graphResidue_eq_signedNative t ht V hV reg)).trans
    (evaluated_native_coboundary t ht V hV reg)

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierCommonCover.graphResidue_native
#print axioms CycleQ2CartierResidueComparison.signedResidue_coboundary
