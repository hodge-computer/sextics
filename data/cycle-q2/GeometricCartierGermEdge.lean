import Proposal.GeometricCartierGermRow
import Proposal.GeometricCartierEvaluatedProjection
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
  refine (projection_eq_evaluated t V hV).trans ?_
  simpa only [CycleQ2LiteralAbelJacobiEvaluationFiber.germToTime, fromFixed,
    CycleQ2RelativeColumn.markedProjection, CycleQ2RelativeColumn.markedToProjective, Category.assoc]
    using (CycleQ2RelativeColumn.markedToMoving_traceProjection V t hV).symm

/-- Express both pulled sections using the original row on the same ordered
gradient pair. Equality of the projective maps is on the full thick curve. -/
theorem pull_edge (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (h : O ≤ overlap α)
    (a k : Fin 3) (β : Fin 2 → Fin 16) (hβ : grad ∘ ![α a, α k] = β)
    (hp : germOpen t O ≤ opensInter (nativeGermCover t V hV) β) :
    deRhamMap (secPullback (f := firstOrderCurveToSurface t) (over_germ t) (U := O) le_rfl) 2
        (affineEdge α h a k) =
      deRhamSecRes (germStructure t) hp 2 (nativeGermRow t V hV β) := by
  have proj := (Category.assoc (firstOrderCurveToSurface t) firstOrderSurfaceToSurface ambient).trans
    (firstOrder_projection t V hV)
  have eqSeed : CycleQ2RelativeColumn.incidenceSeed = mark :=
    CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval_comp
  have hbase : markedProjection V t hV ≫ CycleQ2GeometricHodgeThreefold.toBase coefficients =
      germStructure t ≫ Spec.map (CommRingCat.ofHom mark) := by
    rw [← proj]
    exact projection_over t
  unfold nativeGermRow
  simpa only [eqSeed] using pull_affine_native_row t α h a k proj hbase β hβ hp

/-- Sectionwise realization of the normalized row commutes with taking a
smaller open inside the pair. -/
theorem realized_edge (i j : Fin 16) (Z : (firstOrderCurve t).Opens)
    (hi : Z ≤ nativeGermCover t V hV i) (hj : Z ≤ nativeGermCover t V hV j)
    (hp : Z ≤ opensInter (nativeGermCover t V hV) ![i,j]) :
    CycleQ2FiniteInjectiveCech.edgeValue _ (nativeGermCover t V hV) (CycleQ2RelativeColumn.realizedGermRow t V hV)
      i j Z hi hj = CycleQ2RelativeColumn.nativeTwoRealization (germStructure t) Z
        (deRhamSecRes (germStructure t) hp 2 (nativeGermRow t V hV ![i,j])) := by
  exact realized_native_edge t (nativeGermCover t V hV) (nativeGermRow t V hV) i j Z hi hj hp

end CycleQ2CartierGermEdge
end
