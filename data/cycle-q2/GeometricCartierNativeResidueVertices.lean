import Proposal.GeometricCartierMarkedVertices
import Proposal.GeometricLiteralMovingResidueCurve

/-! The vertex sections and their signed edge identity in the native
Cartier residue quotient. Prepared for fqlx with OpenAI ChatGPT assistance.
See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry
open CycleQ2CartierCommonCover (Index closedOpen)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2FiniteCechDescent (Zero)
open CycleQ2FiniteInjectiveCech (One)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricSheafLocalIso (res)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- The comparison zero-cochain lives on the surface, in the actual residue quotient. -/
def vertexSections (reg : ∀ a, ChartRegular t a) : Zero (residueComplex t).X₃ closedOpen :=
  CycleQ2SignedResidueCech.vertex (curveToSurface t).base (curveForms t) (residueComplex t).X₃
    (curveResidue t reg) closedOpen (vertexGauge t ht V hV) (vertexEndpoint t ht V hV)

/-- The zero-cochain with the sign of the branch's Čech differential. -/
def residuePrimitive (reg : ∀ a, ChartRegular t a) : Zero (residueComplex t).X₃ closedOpen :=
  CycleQ2SignedResidueCech.primitive (curveToSurface t).base (curveForms t) (residueComplex t).X₃
    (curveResidue t reg) closedOpen (vertexGauge t ht V hV) (vertexEndpoint t ht V hV)

theorem residuePrimitive_apply (reg : ∀ a, ChartRegular t a) (i : Index) :
    residuePrimitive t ht V hV reg i =
      -app (curveResidue t reg) (closedOpen i) (vertexGauge t ht V hV i + vertexEndpoint t ht V hV i) :=
  rfl

variable (reg : ∀ a, ChartRegular t a)

/-- The moving residue on the full overlaps of the common cover. -/
def movingResidue : One (residueComplex t).X₃ closedOpen := fun i j =>
  -app (curveResidue t reg) _ (evaluatedProjective t ht V hV i j _ inf_le_left inf_le_right)

/-- On each overlap, the negative projective evaluation and the native
test evaluation differ by the restrictions of the actual vertex sections. -/
theorem evaluated_native_sum (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    -app (curveResidue t reg) W (evaluatedProjective t ht V hV i j W hi hj) +
        app (curveResidue t reg) W (testEdge t ht V hV (nativeChart i) (nativeChart j) (curveOpen t W)
          ((curveLE t hi).trans (withinNative t V hV i)) ((curveLE t hj).trans (withinNative t V hV j))) =
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) -
        res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) :=
  CycleQ2SignedResidueCech.image_signed_edges (curveToSurface t).base (curveForms t) (residueComplex t).X₃
    (curveResidue t reg) closedOpen (vertexGauge t ht V hV) (vertexEndpoint t ht V hV) i j W hi hj _ _
    (signed_curve_edges t ht V hV i j W hi hj)

/-- The signed native test edge carried to the surface by marked-curve adjunction. -/
def signedNativeResidue : One (residueComplex t).X₃ closedOpen := fun i j =>
  app (curveResidue t reg) _ (CycleQ2SignedResidueCech.chartEdge (curveToSurface t).base (curveForms t)
    (CycleQ2LiteralAbelJacobiEvaluationDerived.testCover t V hV)
    (CycleQ2LiteralAbelJacobiEvaluationDerived.evaluatedTest t ht V hV)
    closedOpen nativeChart (withinNative t V hV) i j)

/-- The signed cochain identity in the residue quotient, in the branch's
second-minus-first Čech convention, using the native representative of the test. -/
theorem evaluated_native_coboundary :
    movingResidue t ht V hV reg + signedNativeResidue t ht V hV reg =
      CycleQ2MarkedHodgeGauge.correction closedOpen (residuePrimitive t ht V hV reg) :=
  CycleQ2MarkedHodgeGauge.sum_eq_correction_neg closedOpen (vertexSections t ht V hV reg)
    (movingResidue t ht V hV reg) (signedNativeResidue t ht V hV reg)
    (fun i j => evaluated_native_sum t ht V hV reg i j _ inf_le_left inf_le_right)

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.evaluated_native_coboundary
