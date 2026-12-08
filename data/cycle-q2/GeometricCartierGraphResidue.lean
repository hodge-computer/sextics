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
open CycleQ2ProjectiveColumnFaces (N)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2LiteralMovingDivisorChern (VertexIndex pivotCover)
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

def refinedValue {L M N : Type} [SemilatticeInf L] (A : M → L) (B : N → L)
    {F : L → Type} (g : ∀ a b W, W ≤ B a → W ≤ B b → F W) (i j : M × N) (W : L)
    (hi : W ≤ A i.1 ⊓ B i.2) (hj : W ≤ A j.1 ⊓ B j.2) : F W :=
  g i.2 j.2 W (hi.trans inf_le_right) (hj.trans inf_le_right)

def pivotGraph (a b : VertexIndex) (W : S.Opens) (ha : W ≤ pivotCover a) (hb : W ≤ pivotCover b) :
    Sections (residueComplex t).X₃ W := graphOn t reg ht V hV a.1 b.1 W (ha.trans inf_le_left) (hb.trans inf_le_left)

abbrev closedAtlas (i : Fin N) := signedInclusion ⁻¹ᵁ markedAtlas i

/-- Adjunction of the computed native graph numerator on the common cover. -/
def graphResidue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    Sections (residueComplex t).X₃ W :=
  graphOn t reg ht V hV (original i) (original j) W (hi.trans (withinNative i)) (hj.trans (withinNative j))

/-- The edge obtained from the graph numerator, in the evaluated native test
charts on this surface overlap. -/
theorem graphResidue_native (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj = app (curveResidue t reg) W
      (edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV) (chartIndex (original i))
        (chartIndex (original j)) ((curveToSurface t) ⁻¹ᵁ W) (curveWithin t V hV i W hi) (curveWithin t V hV j W hj)) := by
  let Z := (curveToSurface t) ⁻¹ᵁ W
  let hu := curveSub t (hi.trans (withinNative i))
  let hv := curveSub t (hj.trans (withinNative j))
  have e := congrArg (fun c => edgeValue (curveForms t) (vertexOpen t) c (original i) (original j) Z hu hv)
    (numerator_cochain_eq t V hV ht)
  exact congrArg (app (curveResidue t reg) W) (e.trans (nativeTest_edge t V hV ht (original i) (original j) Z hu hv))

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
