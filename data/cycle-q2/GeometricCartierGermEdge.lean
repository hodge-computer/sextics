import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricMarkedGermDetection

/-! The moving edge and the fixed column on the first-order curve, before
time contraction. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierGermEdge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2FirstOrderCurve CycleQ2FirstOrderSurface
open CycleQ2ProjectiveColumnFaces (ambient N grad atlas column base)
open CycleQ2ProjectiveCartierSpecialization (mark markedBase over_coefficients)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure)
open CycleQ2RelativeColumn (coefficients markedProjection nativeGermRow nativeGermCover fiberRow patch row)
open CycleQ2RelativeRowSpecialization (changeForms)
open CycleQ2CartierCurveVelocity (germOpen)
open CycleQ2CartierFaceEvaluation (overlap markedEdge)
open CycleQ2CartierContractedEdges (affineEdge)
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- The projective projection used to restrict the moving column is the marked
projection on the entire first-order curve. -/
theorem firstOrder_projection :
    firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface ≫ ambient = markedProjection V t hV := by
  refine Eq.trans ?_ (CycleQ2RelativeColumn.markedToMoving_projection V t hV).symm
  symm
  let τ := (CycleQ2LiteralIncidenceTimeFamily.firstOrderIso t).hom
  let π := pullback.snd CycleQ2LiteralIncidenceTimeCurve.timeTangent (CycleQ2LiteralIncidenceTimeFamily.toCurve t)
  let n := (CycleQ2GeometricHodgeThreefoldIncidence.nativeIso CycleQ2LiteralIncidenceCylinderMap.universalPoint).inv
  refine (congrArg (fun z => τ ≫ π ≫ z)
    (CycleQ2LiteralIncidenceCylinderMap.toFixedThreefold_original_assoc t n)).trans ?_
  refine (CycleQ2LiteralIncidenceTimeFamily.firstOrderIso_toOriginal_assoc t
    (CycleQ2LiteralIncidenceCylinderMap.originalToAmbient t ≫ n)).trans ?_
  dsimp only [CycleQ2LiteralIncidenceCylinderMap.originalToAmbient, ambient, n]
  simp only [Category.assoc]
  exact firstOrderCurveToSurface_original_assoc t _

theorem over_germ : firstOrderCurveToSurface t ≫ markedBase = germStructure t := CycleQ2CartierCurveVelocity.over_germ t

/-- Express both pulled sections using the original row on the same ordered
gradient pair. Equality of the projective maps is on the full thick curve. -/
theorem pull_edge (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (h : O ≤ overlap α)
    (a k : Fin 3) (β : Fin 2 → Fin 16) (hβ : grad ∘ ![α a, α k] = β)
    (hp : germOpen t O ≤ opensInter (nativeGermCover t V hV) β) :
    deRhamMap (secPullback (f := firstOrderCurveToSurface t) (over_germ t) (U := O) le_rfl) 2
        (affineEdge α h a k) =
      deRhamSecRes (germStructure t) hp 2 (nativeGermRow t V hV β) := by
  subst β
  let κ := firstOrderCurveToSurface t
  let M := firstOrderSurfaceToSurface
  let b := grad ∘ ![α a, α k]
  have eqSeed : CycleQ2RelativeColumn.incidenceSeed = mark :=
    CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval_comp
  have proj : (κ ≫ M) ≫ ambient = markedProjection V t hV :=
    (Category.assoc _ _ _).trans (firstOrder_projection t V hV)
  rw [affineEdge, CycleQ2RelativeColumn.pullback_restrict, markedEdge]
  rw [CycleQ2RelativeColumn.section_comp mark (over_germ t) over_coefficients]
  rw [CycleQ2CartierCechCup.edge, CycleQ2RelativeColumn.pullback_restrict]
  unfold nativeGermRow
  rw [CycleQ2RelativeColumn.fiberRow_on_subopen]
  simp only [eqSeed]
  apply congrArg (changeForms mark (germStructure t) (germOpen t O) 2)
  change ((deRhamMap _ 2).comp (deRhamMap _ 2)) (row coefficients 0 b) = _
  rw [← deRhamMap_comp]
  apply congrArg (fun q => deRhamMap q 2 (row coefficients 0 b))
  ext x
  change (ambient.appLE _ _ _ ≫ (κ ≫ M).appLE _ _ _).hom x = _
  rw [Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun q : Γ(CycleQ2GeometricHodgeThreefold.threefold coefficients, opensInter (patch coefficients) b) ⟶
    Γ(firstOrderCurve t,germOpen t O) => q.hom x) (CycleQ2RelativeHodgePullback.appLE_of_eq proj _ _)

/-- Sectionwise realization of the normalized row commutes with taking a
smaller open inside the pair. -/
theorem realized_edge (i j : Fin 16) (Z : (firstOrderCurve t).Opens)
    (hi : Z ≤ nativeGermCover t V hV i) (hj : Z ≤ nativeGermCover t V hV j)
    (hp : Z ≤ opensInter (nativeGermCover t V hV) ![i,j]) :
    CycleQ2FiniteInjectiveCech.edgeValue _ (nativeGermCover t V hV) (CycleQ2RelativeColumn.realizedGermRow t V hV)
      i j Z hi hj = CycleQ2RelativeColumn.nativeTwoRealization (germStructure t) Z
        (deRhamSecRes (germStructure t) hp 2 (nativeGermRow t V hV ![i,j])) := by
  unfold CycleQ2FiniteInjectiveCech.edgeValue CycleQ2RelativeColumn.realizedGermRow CycleQ2RelativeColumn.realizedRow
  rw [CycleQ2GeometricSheafLocalIso.res_comp, CycleQ2RelativeColumn.nativeTwoRealization_restrict]

end CycleQ2CartierGermEdge
end
