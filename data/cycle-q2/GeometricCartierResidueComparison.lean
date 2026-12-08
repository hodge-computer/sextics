import Proposal.GeometricCartierNativeResidueVertices
import Proposal.GeometricCartierMovingPoles
import Proposal.GeometricCartierPoleResidueLift
import Proposal.GeometricSignedResidueCech
import Proposal.GeometricCartierCurveEvaluation
import Proposal.GeometricCartierGermEdge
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
open CycleQ2RelativeColumn (markedIndex markedGerm_patch markedProjection)
open CycleQ2CartierGermEdge (firstOrder_projection)

theorem movingVertex_index (m : Fin N) : markedIndex (movingVertex m) = grad m :=
  movingVertex_gradient m

variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem germ_within_gradient (m : Fin N) (O : firstOrderSurface.Opens)
    (h : O ≤ CycleQ2ProjectiveCartierSpecialization.markedAtlas m) :
    CycleQ2CartierCurveVelocity.germOpen t O ≤ CycleQ2RelativeColumn.markedGermCover t V hV (movingVertex m) := by
  rw [markedGerm_patch, movingVertex_index, ← firstOrder_projection t V hV]
  exact (firstOrderCurveToSurface t).preimage_mono (h.trans (firstOrderSurfaceToSurface.preimage_mono inf_le_left))

open CycleQ2RelativeColumn (markedGermCover markedGermEdges nativeGermCover realizedGermRow)
open CycleQ2LiteralAbelJacobiEvaluationGlobal (germEvaluation)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germTwoForms)
open CycleQ2GeometricModuleLocalIso (addSheaf)

/-- Factor the evaluated projective edge through the actual native column
on the first-order curve. The restrictions take place before time evaluation. -/
theorem evaluatedProjective_on_germ (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j)
    (Z : (CycleQ2FirstOrderCurve.firstOrderCurve t).Opens)
    (hz : curveOpen t W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z)
    (hu : Z ≤ markedGermCover t V hV (movingVertex i.1)) (hv : Z ≤ markedGermCover t V hV (movingVertex j.1)) :
    evaluatedProjective t ht V hV i j W hi hj = res (curveForms t) hz
      (app (CycleQ2RelativeColumn.additiveModuleMap _ (germEvaluation t ht)) Z
        (edgeValue _ (nativeGermCover t V hV) (realizedGermRow t V hV)
          (markedIndex (movingVertex i.1)) (markedIndex (movingVertex j.1)) Z
          (hu.trans (markedGerm_patch t V hV _).le) (hv.trans (markedGerm_patch t V hV _).le))) := by
  rw [← CycleQ2RelativeColumn.markedGerm_edgeValue t V hV _ _ Z hu hv]
  unfold evaluatedProjective
  rw [← CycleQ2MarkedColumnSpread.markedCochain_eq]
  let P := patch (movingVertex i.1) ⊓ patch (movingVertex j.1)
  exact CycleQ2LiteralAbelJacobiQEvaluationTransport.alongSquare_restrict
    (seedCurveToFirstOrderCurve t) (germToTime t V hV) (seedToTime t V hV) (seed_germ_to_time t V hV)
    (CycleQ2LiteralAbelJacobiEvaluationGerm.toGerm t V hV) (germEvaluation t ht)
    ((toThreefold V t) ⁻¹ᵁ P) Z (le_inf hu hv) (curveOpen t W) hz (gradientPair t V hV i j W hi hj)
    (app (qAdd V t) P (CycleQ2MarkedColumnSpread.markedCochain (movingVertex i.1) (movingVertex j.1)))

variable (reg : ∀ a, ChartRegular t a)

/-- Adjunction of the negative time-evaluated projective edge plus the signed graph
is the first vertex section minus the second on every common subopen. -/
theorem evaluatedProjective_add_graph (i j : Index) (W : Surface.Opens)
    (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    -app (curveResidue t reg) W (evaluatedProjective t ht V hV i j W hi hj) +
        graphResidue t reg ht V hV i j W hi hj =
      res (residueComplex t).X₃ hi (vertexSections t ht V hV reg i) -
        res (residueComplex t).X₃ hj (vertexSections t ht V hV reg j) := by
  rw [CycleQ2CartierCommonCover.graphResidue_native]
  exact evaluated_native_sum t ht V hV reg i j W hi hj

private theorem projective_diagonal (a b : Vertex) (hab : a = b) {U : (Curve t).Opens}
    (h : U ≤ evalOpen t V hV (patch a ⊓ patch b)) :
    evaluateOn t ht V hV h (projectiveOne a b) = 0 := by
  subst b
  have d := oneCocycle_diagonal projectiveOne CycleQ2MarkedGradientCover.projectiveOne_closed a
    (patch a ⊓ patch a) inf_le_left
  have hz : projectiveOne a a = 0 :=
    (CycleQ2GeometricSheafLocalIso.res_self HodgeSheaf _ _).symm.trans d
  rw [hz, map_zero]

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
  let Z := CycleQ2CartierCurveVelocity.germOpen t O
  let i := movingVertex (α a).1
  let j := movingVertex (α k).1
  have hi := germ_within_gradient t V hV (α a).1 O
    (h.trans (opensInter_le CycleQ2ProjectiveCartierSpecialization.markedAtlas (movingCharts α) a))
  have hj := germ_within_gradient t V hV (α k).1 O
    (h.trans (opensInter_le CycleQ2ProjectiveCartierSpecialization.markedAtlas (movingCharts α) k))
  have hp : Z ≤ opensInter (nativeGermCover t V hV) ![markedIndex i,markedIndex j] := by
    apply le_iInf
    intro n
    fin_cases n
    · exact hi.trans (markedGerm_patch t V hV i).le
    · exact hj.trans (markedGerm_patch t V hV j).le
  have hβ : grad ∘ ![(movingCharts α) a,(movingCharts α) k] = ![markedIndex i,markedIndex j] := by
    funext n
    fin_cases n
    · exact (movingVertex_index _).symm
    · exact (movingVertex_index _).symm
  have e := evaluatedProjective_on_germ t ht V hV (α a) (α k) _ ha hk Z
    (CycleQ2CartierCurveVelocity.closed_square t O).le hi hj
  rw [CycleQ2CartierGermEdge.realized_edge t V hV _ _ Z _ _ hp,
    ← CycleQ2CartierGermEdge.pull_edge t V hV (movingCharts α) h a k _ hβ hp] at e
  rw [CycleQ2CartierCurveEvaluation.pull_nativeOne, hb, e]
  exact (CycleQ2CartierCurveEvaluation.evaluate_form t O ht (nativeChart (α a))
    (CycleQ2CartierCurveVelocity.on_coordinate t O (α a) ha) (affineEdge (movingCharts α) h a k)).symm

/-- On every framed affine overlap the sum of the actual moving and signed
graph residues is the restriction from the first vertex minus the second. -/
theorem poleOn_add_graph :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) +
        graphResidue t reg ht V hV (α a) (α k) (fiberOpen O) ha hk =
      res (residueComplex t).X₃ ha (vertexSections t ht V hV reg (α a)) -
        res (residueComplex t).X₃ hk (vertexSections t ht V hV reg (α k)) := by
  obtain ⟨b, hb, e⟩ := poleOn_curve_coefficient t ht reg α hO h f a k ha
  rw [e, pullback_lift_eq_projective t ht V hV α h a k ha hk b hb]
  exact evaluatedProjective_add_graph t ht V hV reg _ _ _ ha hk

end AffineNumerator

theorem movingResidue_on_affine (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
    (h : O ≤ overlap (fun l => (α l).1)) (f : FrameData (signedInclusion ⁻¹ᵁ O)) (a k : Fin 3)
    (ha : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α a)) (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α k)) :
    edgeValue _ closedOpen (movingResidue t ht V hV reg) (α a) (α k) _ ha hk =
      app (residueComplex t).g _ (poleOn (fun l => (α l).1) hO h t reg f a k) := by
  apply add_right_cancel (b := graphResidue t reg ht V hV (α a) (α k) _ ha hk)
  rw [poleOn_add_graph t ht V hV reg α hO h f a k ha hk]
  unfold edgeValue movingResidue
  rw [map_neg, ← app_res]
  change -app (curveResidue t reg) _ (res (curveForms t) (curveLE t (le_inf ha hk))
    (evaluatedProjective t ht V hV (α a) (α k) _ inf_le_left inf_le_right)) + _ = _
  rw [evaluatedProjective, evaluate_restrict]
  exact evaluatedProjective_add_graph t ht V hV reg _ _ _ ha hk

/-- The actual divided poles determine the global overlap sections uniquely.
Any difference would survive on an affine open, where either endpoint
provides a native Cartier frame. -/
theorem movingResidue_unique (c : One (residueComplex t).X₃ closedOpen)
    (local_poles : ∀ (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
      (h : O ≤ overlap (fun l => (α l).1)) (f : FrameData (signedInclusion ⁻¹ᵁ O)) (a k : Fin 3)
      (ha : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α a)) (hk : signedInclusion ⁻¹ᵁ O ≤ closedOpen (α k)),
      edgeValue _ closedOpen c (α a) (α k) _ ha hk =
        app (residueComplex t).g _ (poleOn (fun l => (α l).1) hO h t reg f a k)) :
    c = movingResidue t ht V hV reg := by
  apply CycleQ2CartierAffineEdgeDescent.eq_of_affine_edges
  intro i j O hO h hi hj
  let α := CycleQ2CartierAffineEdgeDescent.pair i j
  let f := CycleQ2LiteralMovingDivisorChern.frameAt i.2 _ (hi.trans inf_le_right)
  exact (local_poles α hO h f 0 1 hi hj).trans (movingResidue_on_affine t ht V hV reg α hO h f 0 1 hi hj).symm

/-- The branch's Čech differential takes the second restriction minus the
first, so its primitive for the two residues is the negative of the displayed
vertex sections. -/
theorem signedResidue_coboundary :
    movingResidue t ht V hV reg +
        (fun i j => graphResidue t reg ht V hV i j _ inf_le_left inf_le_right) =
      CycleQ2MarkedHodgeGauge.correction closedOpen (residuePrimitive t ht V hV reg) := by
  change _ = CycleQ2MarkedHodgeGauge.correction closedOpen (-vertexSections t ht V hV reg)
  apply CycleQ2MarkedHodgeGauge.sum_eq_correction_neg
  exact fun i j => evaluatedProjective_add_graph t ht V hV reg i j _ inf_le_left inf_le_right

open CycleQ2FiniteInjectiveCech (IsOneCocycle)
open CycleQ2FiniteCechHOne (cechOneClass)
open CycleQ2CartierCommonCover (closed_cover signedPole signedPole_connecting signedPole_graphResidue)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

/-- The two residues are closed and have opposite classes in the first
sheaf cohomology of the marked residue quotient. -/
theorem movingResidue_class_eq_neg_graph :
    let m := movingResidue t ht V hV reg
    let g : One (residueComplex t).X₃ closedOpen :=
      fun i j => graphResidue t reg ht V hV i j _ inf_le_left inf_le_right
    ∃ (hm : IsOneCocycle _ closedOpen m) (hg : IsOneCocycle _ closedOpen g),
      cechOneClass closedOpen closed_cover m hm = -cechOneClass closedOpen closed_cover g hg := by
  let g : One (residueComplex t).X₃ closedOpen :=
    fun i j => graphResidue t reg ht V hV i j _ inf_le_left inf_le_right
  have eg : g = CycleQ2FiniteCechDescent.mapOne closedOpen (residueComplex t).g (signedPole t reg ht) := by
    funext i j
    have e := signedPole_graphResidue t reg ht V hV i j (closedOpen i ⊓ closedOpen j) inf_le_left inf_le_right
    exact e.symm.trans (congrArg (app (residueComplex t).g _) (CycleQ2GeometricSheafLocalIso.res_self _ _ _))
  have hg : IsOneCocycle _ closedOpen g := eg ▸ (signedPole_connecting t reg ht).choose
  obtain ⟨hm, he⟩ := CycleQ2MarkedHodgeGauge.class_eq_neg_of_sum closedOpen
    (residuePrimitive t ht V hV reg) closed_cover (movingResidue t ht V hV reg) g hg (signedResidue_coboundary t ht V hV reg)
  exact ⟨hm, hg, he⟩

end CycleQ2CartierResidueComparison
end

#print axioms CycleQ2CartierResidueComparison.evaluatedProjective_add_graph
#print axioms CycleQ2CartierResidueComparison.poleOn_add_graph_same_chart

#print axioms CycleQ2CartierResidueComparison.poleOn_curve_coefficient

#print axioms CycleQ2CartierResidueComparison.poleOn_add_graph
#print axioms CycleQ2CartierResidueComparison.movingResidue_unique
#print axioms CycleQ2CartierResidueComparison.signedResidue_coboundary
#print axioms CycleQ2CartierResidueComparison.movingResidue_class_eq_neg_graph
