import Proposal.GeometricCartierResidueEdges
import Proposal.GeometricCartierMovingPoles
import Proposal.GeometricCartierPoleResidueLift
import Proposal.GeometricSignedResidueCech
import Proposal.GeometricCartierCurveEvaluation
import Proposal.GeometricMarkedHodgeGauge

/-! Vertex sections comparing the marked projective column with the signed graph
on the common Cartier cover. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace CycleQ2CartierResidueComparison

open CategoryTheory AlgebraicGeometry
open CycleQ2CartierCommonCover (Index closedOpen graphResidue)
open CycleQ2ProjectiveColumnFaces (N grad ambient)
open CycleQ2CartierMarkedSurfaceFiber (signedInclusion)
open CycleQ2FirstOrderSurface (firstOrderSurface firstOrderSurfaceToSurface)
open CycleQ2FirstOrderCurve (firstOrderCurveToSurface firstOrderCurveToSurface_original_assoc)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest evaluationAdd)
open CycleQ2LiteralAbelJacobiEvaluationFiber (seedToTime germToTime seed_germ_to_time)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold qAdd)
open CycleQ2LiteralThreefoldHodgeCech (Threefold HodgeSheaf)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue imageCurveForms)
open CycleQ2LiteralMovingResidueExact (residueComplex)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2InjectiveCech (Sections)
open CycleQ2GeometricSheafLocalIso (res res_comp)
open CycleQ2CechTwoToDerived (app app_res)
open CycleQ2FiniteCechDescent (Zero)
open CycleQ2FiniteInjectiveCech (One edgeValue oneCocycle_diagonal)
open CycleQ2MarkedGradientCover (Vertex patch patch_le vertexOne projectiveOne)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

variable (reg : ∀ a, ChartRegular t a)

open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2CartierMovingPoles (poleOn poleOn_same_chart)
open CycleQ2SeedSectionDivisorTransitions (FrameData)

/-- When the moving chart repeats, the signed graph residue is exactly the
difference of the two restricted vertex sections on any common subopen. -/
theorem graphResidue_same_moving_chart (i j : Index) (hm : i.1 = j.1)
    (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    graphResidue t reg ht V hV i j W hi hj =
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) -
      res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) := by
  have hz : evaluatedProjective t ht V hV i j W hi hj = 0 :=
    projective_diagonal t ht V hV _ _ (congrArg movingVertex hm) (gradientPair t V hV i j W hi hj)
  simpa only [hz, map_zero, neg_zero, zero_add] using
    evaluatedProjective_add_graph t ht V hV reg i j W hi hj

/-- For repeated moving charts this computes the coboundary for the actual
divided pole, even when the two native endpoints are different. -/
theorem poleOn_add_graph_same_chart (α : Fin 3 → Index) {O : firstOrderSurface.Opens}
    (hO : IsAffineOpen O) (h : O ≤ overlap (fun l => (α l).1))
    (f : FrameData (signedInclusion ⁻¹ᵁ O)) (a k : Fin 3) (hm : (α a).1 = (α k).1)
    (ha : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α a)) (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α k)) :
    app (residueComplex t).g _ (poleOn (fun l => (α l).1) hO h t reg f a k) +
        graphResidue t reg ht V hV (α a) (α k) _ ha hk =
      res (residueComplex t).X₃ ha (vertexSections t ht V hV reg (α a)) -
        res (residueComplex t).X₃ hk (vertexSections t ht V hV reg (α k)) := by
  rw [poleOn_same_chart _ hO h t reg f a k hm, map_zero, zero_add]
  exact graphResidue_same_moving_chart t ht V hV reg _ _ hm _ ha hk

/-- On an affine overlap exhibiting the residue mismatch, the two vertex
sections have distinct restrictions in the actual residue quotient. -/
theorem exists_affine_vertex_difference :
    ∃ (i j : Index) (_ : i.1 = j.1) (O : firstOrderSurface.Opens) (_ : IsAffineOpen O)
      (_ : O ≤ overlap (fun _ => i.1)) (hi : signedInclusion ⁻¹ᵁ O ≤ closedOpen i)
      (hj : signedInclusion ⁻¹ᵁ O ≤ closedOpen j),
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) ≠
      res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) := by
  obtain ⟨i, j, hm, O, hO, h, hi, hj, hne⟩ :=
    CycleQ2CartierMovingPoles.exists_affine_residue_mismatch t reg ht V hV
  rw [poleOn_same_chart (fun _ => i.1) hO h t reg _ 0 1 rfl, map_zero] at hne
  refine ⟨i, j, hm, O, hO, h, hi, hj, ?_⟩
  intro he
  exact hne ((graphResidue_same_moving_chart t ht V hV reg i j hm _ hi hj).trans (sub_eq_zero.mpr he)).symm

section AffineNumerator
open HodgeComputer.CechDeRham
open CycleQ2CartierAffineTime (signedBase nativeOne)
open CycleQ2CartierContractedEdges (affineEdge)
open CycleQ2LiteralMovingResidueCurve (pullbackForms)
open CycleQ2ThreefoldContractionAlongMap (along)
variable (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
    (h : O ≤ overlap (fun l => (α l).1)) (f : FrameData (fiberOpen O)) (a k : Fin 3)
    (ha : fiberOpen O ≤ closedOpen (α a)) (hk : fiberOpen O ≤ closedOpen (α k))

/-- The affine Cartan coefficient of the moving edge is the very one-form
obtained by evaluating its marked projective representative on the curve. -/
theorem pullback_lift_eq_projective (b : deRhamSec signedBase (fiberOpen O) 1)
    (hb : let p := nativeChart (α a)
      let w := CycleQ2CartierCurveVelocity.covector t O ht p (CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha)
      let π := CycleQ2CartierContractedEdges.toCurve t (fiberOpen O)
      CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap π 1 b =
        along 1 (π.comp (CycleQ2CartierAffineTime.reduction O)) w (affineEdge (movingCharts α) h a k)) :
    app (pullbackForms t) (fiberOpen O) (nativeOne _ b) = evaluatedProjective t ht V hV (α a) (α k) _ ha hk := by
  rw [CycleQ2CartierCurveEvaluation.pull_nativeOne, hb]
  exact (CycleQ2CartierCurveEvaluation.evaluate_form t O ht (nativeChart (α a))
    (CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha) (affineEdge (movingCharts α) h a k)).symm.trans
      (evaluated_affine_eq_projective t ht V hV α h a k ha hk)

end AffineNumerator

end CycleQ2CartierResidueComparison
end

#print axioms CycleQ2CartierResidueComparison.evaluatedProjective_add_graph
#print axioms CycleQ2CartierResidueComparison.poleOn_add_graph_same_chart

#print axioms CycleQ2CartierResidueComparison.poleOn_curve_coefficient

#print axioms CycleQ2CartierResidueComparison.poleOn_add_graph
#print axioms CycleQ2CartierResidueComparison.movingResidue_unique
#print axioms CycleQ2CartierResidueComparison.signedResidue_coboundary
#print axioms CycleQ2CartierResidueComparison.movingResidue_class_eq_neg_graph
