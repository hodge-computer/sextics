import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricLiteralAbelJacobiEvaluationFiber
import Proposal.GeometricLiteralAbelJacobiQPullback

/-! Both time evaluation and the moving Cartier edge use the same projection
from the first-order curve to the projective coefficient family.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierGermEdge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2FirstOrderCurve CycleQ2FirstOrderSurface
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2ProjectiveColumnFaces (ambient)
open CycleQ2LiteralAbelJacobiEvaluationFiber (germToTime)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold)
open CycleQ2LiteralAmbientCylinder (fixedIso)
open CycleQ2LiteralIncidenceTimeCurve (seedSextic)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint toFixedThreefold)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso)

/-- The fixed threefold included in the original projective family. -/
def fromFixed :=
  fixedIso.inv ≫ pullback.snd seedSextic universalAmbientToBase ≫ (nativeIso universalPoint).inv

private theorem projection_from_time (t : Fin 3 → ℂ) :
    (CycleQ2LiteralIncidenceTimeFamily.firstOrderIso t).hom ≫ pullback.snd _ _ ≫ toFixedThreefold t ≫
        pullback.snd seedSextic universalAmbientToBase ≫ (nativeIso universalPoint).inv =
      firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface ≫ ambient := by
  let τ := (CycleQ2LiteralIncidenceTimeFamily.firstOrderIso t).hom
  let π := pullback.snd CycleQ2LiteralIncidenceTimeCurve.timeTangent (CycleQ2LiteralIncidenceTimeFamily.toCurve t)
  let n := (nativeIso universalPoint).inv
  refine (congrArg (fun z => τ ≫ π ≫ z)
    (CycleQ2LiteralIncidenceCylinderMap.toFixedThreefold_original_assoc t n)).trans ?_
  refine (CycleQ2LiteralIncidenceTimeFamily.firstOrderIso_toOriginal_assoc t
    (CycleQ2LiteralIncidenceCylinderMap.originalToAmbient t ≫ n)).trans ?_
  dsimp only [CycleQ2LiteralIncidenceCylinderMap.originalToAmbient, ambient, n]
  simp only [Category.assoc]
  exact firstOrderCurveToSurface_original_assoc t _

/-- The pole and the chart evaluation pull through the same projective map on
the entire first-order curve. -/
theorem projection_eq_evaluated (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface ≫ ambient =
      (germToTime t V hV ≫ toThreefold V t) ≫ fromFixed := by
  symm
  simp only [germToTime, toThreefold, fromFixed, Category.assoc, Iso.hom_inv_id_assoc]
  exact (CycleQ2LiteralAbelJacobiTimeProjection.firstOrder_to_q_assoc V t hV
    (pullback.snd seedSextic universalAmbientToBase ≫ (nativeIso universalPoint).inv)).trans (projection_from_time t)

end CycleQ2CartierGermEdge
end
#print axioms CycleQ2CartierGermEdge.projection_eq_evaluated
