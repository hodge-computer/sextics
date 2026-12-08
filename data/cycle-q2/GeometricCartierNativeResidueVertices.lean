import Proposal.GeometricCartierMarkedVertices
import Proposal.GeometricCartierDividedPole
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

private theorem neg_image_restrict {X Y : TopCat.{0}} (f : X ⟶ Y)
    (F : CycleQ2GeometricSheafLocalIso.AddSheaf X) (Q : CycleQ2GeometricSheafLocalIso.AddSheaf Y)
    (J : (TopCat.Sheaf.pushforward AddCommGrpCat f).obj F ⟶ Q)
    {O W : TopologicalSpace.Opens Y} (h : W ≤ O)
    (x : F.obj.obj (Opposite.op ((TopologicalSpace.Opens.map f).obj O)))
    (y : F.obj.obj (Opposite.op ((TopologicalSpace.Opens.map f).obj W)))
    (e : res F (fun _ hx => h hx) x = y) :
    res Q h (-app J O x) = -app J W y :=
  ((res Q h).map_neg _).trans (congrArg Neg.neg
    ((NatTrans.naturality_apply J.hom (homOfLE h).op x).symm.trans (congrArg (app J W) e)))

/-- Restriction of the moving comparison cochain to any smaller common open. -/
theorem movingResidue_restrict (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    CycleQ2FiniteInjectiveCech.edgeValue (residueComplex t).X₃ closedOpen (movingResidue t ht V hV reg) i j W hi hj =
      -app (curveResidue t reg) W (evaluatedProjective t ht V hV i j W hi hj) :=
  neg_image_restrict (curveToSurface t).base (curveForms t) (residueComplex t).X₃ (curveResidue t reg)
    (le_inf hi hj) _ _ (evaluate_restrict t ht V hV (gradientPair t V hV i j _ inf_le_left inf_le_right)
      (curveLE t (le_inf hi hj)) _)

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

open CycleQ2MarkedGradientCover (Vertex patch projectiveOne projectiveOne_closed)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2LiteralThreefoldHodgeCech (HodgeSheaf)
open CycleQ2FiniteInjectiveCech (oneCocycle_diagonal)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2FirstOrderSurface (firstOrderSurface)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2CartierMovingPoles (poleOn poleOn_same_chart)
open CycleQ2SeedSectionDivisorTransitions (FrameData)

theorem projective_diagonal (a b : Vertex) (hab : a = b) {U : (Curve t).Opens}
    (h : U ≤ evalOpen t V hV (patch a ⊓ patch b)) :
    evaluateOn t ht V hV h (projectiveOne a b) = 0 := by
  subst b
  have e := oneCocycle_diagonal projectiveOne projectiveOne_closed a (patch a ⊓ patch a) inf_le_left
  have hz : projectiveOne a a = 0 :=
    (CycleQ2GeometricSheafLocalIso.res_self HodgeSheaf _ _).symm.trans e
  rw [hz, map_zero]

private theorem remove_zero_edge {M A : Type*} [AddCommGroup M] [AddCommGroup A]
    (J : M →+ A) (x : M) (g b : A) (hx : x = 0) (h : -J x + g = b) : g = b := by
  simpa only [hx, J.map_zero, neg_zero, zero_add] using h

/-- Even with different native endpoints, a repeated moving chart has zero
moving pole. The signed native residue is precisely the vertex difference. -/
theorem poleOn_add_native_same_chart (α : Fin 3 → Index) {O : firstOrderSurface.Opens}
    (hO : IsAffineOpen O) (h : O ≤ overlap (fun l => (α l).1))
    (f : FrameData (signedInclusion ⁻¹ᵁ O)) (a k : Fin 3) (hm : (α a).1 = (α k).1)
    (ha : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α a)) (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α k)) :
    app (residueComplex t).g _ (poleOn (fun l => (α l).1) hO h t reg f a k) +
        (show CycleQ2InjectiveCech.Sections (residueComplex t).X₃ (signedInclusion ⁻¹ᵁ O) from
          app (curveResidue t reg) (signedInclusion ⁻¹ᵁ O) (testEdge t ht V hV (nativeChart (α a)) (nativeChart (α k))
          (curveOpen t (signedInclusion ⁻¹ᵁ O)) ((curveLE t ha).trans (withinNative t V hV _))
          ((curveLE t hk).trans (withinNative t V hV _)))) =
      res (residueComplex t).X₃ ha (vertexSections t ht V hV reg (α a)) -
        res (residueComplex t).X₃ hk (vertexSections t ht V hV reg (α k)) := by
  have hz : evaluatedProjective t ht V hV (α a) (α k) _ ha hk = 0 :=
    projective_diagonal t ht V hV _ _ (congrArg movingVertex hm) (gradientPair t V hV _ _ _ ha hk)
  rw [poleOn_same_chart _ hO h t reg f a k hm, map_zero, zero_add]
  exact remove_zero_edge (app (curveResidue t reg) (signedInclusion ⁻¹ᵁ O)) _ _ _ hz
    (evaluated_native_sum t ht V hV reg (α a) (α k) _ ha hk)

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.evaluated_native_coboundary
#print axioms CycleQ2CartierResidueComparison.poleOn_add_native_same_chart
