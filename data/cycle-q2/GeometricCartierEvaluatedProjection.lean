import Proposal.GeometricCartierCurveVelocity
import Proposal.GeometricMarkedProjectiveInclusion
import Proposal.GeometricLiteralAbelJacobiEvaluationFiber
import Proposal.GeometricLiteralAbelJacobiQPullback
import Proposal.GeometricLiteralAbelJacobiQChart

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
abbrev fromFixed := CycleQ2RelativeColumn.markedToProjective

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
  simp only [germToTime, toThreefold, fromFixed, CycleQ2RelativeColumn.markedToProjective, Category.assoc, Iso.hom_inv_id_assoc]
  exact (CycleQ2LiteralAbelJacobiTimeProjection.firstOrder_to_q_assoc V t hV
    (pullback.snd seedSextic universalAmbientToBase ≫ (nativeIso universalPoint).inv)).trans (projection_from_time t)

end CycleQ2CartierGermEdge
end
#print axioms CycleQ2CartierGermEdge.projection_eq_evaluated

noncomputable section
namespace CycleQ2LiteralThreefoldVertexPoint
open CategoryTheory AlgebraicGeometry
open CycleQ2LiteralAbelJacobiEvaluationFiber (seedChart seedToTime seedChart_opensRange)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold)
open CycleQ2LiteralAbelJacobiQChart (closedChart_toSmoothThreefold)
open CycleQ2LiteralAbelJacobiTimeCharts (closedChart)
open CycleQ2LiteralAbelJacobiContraction (toCurve)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedChart chartInclusion)
open CycleQ2SpecializedCurveCoordinateChart (specializedCoordinatePatch)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2SeedSectionCurveRows (seed)
variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) (hV : seedBasePoint ∈ V)
private abbrev proj := seedToTime t V hV ≫ toThreefold V t

theorem seed_chart_square (i : Fin 4) : seedChart t i ≫ proj V t hV =
    Spec.map (CommRingCat.ofHom (toCurve t i).toRingHom) ≫ chartInclusion i := by
  simpa only [seedChart, proj, seedToTime, closedChart, toThreefold, Category.assoc] using
    closedChart_toSmoothThreefold V t hV i

private theorem range_within {X Y Z : Scheme} (j : Z ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Y) {U : Y.Opens} (b : Z ⟶ U.toScheme) (h : j ≫ f = b ≫ U.ι) :
    j.opensRange ≤ f ⁻¹ᵁ U := by
  rintro _ ⟨z,rfl⟩
  change (j ≫ f) z ∈ U
  rw [h]
  exact (b z).property

private theorem seed_range_within (i : Fin 4) :
    (seedChart t i).opensRange ≤ proj V t hV ⁻¹ᵁ fixedOpen i :=
  range_within (seedChart t i) (proj V t hV)
    (Spec.map (CommRingCat.ofHom (toCurve t i).toRingHom) ≫ (fixedChart i).hom)
    ((seed_chart_square V t hV i).trans (Category.assoc _ _ _).symm)

theorem seed_chart_within (i : Fin 4) :
    type_of% ((seedChart_opensRange t i).ge.trans (seed_range_within V t hV i)) :=
  (seedChart_opensRange t i).ge.trans (seed_range_within V t hV i)

end CycleQ2LiteralThreefoldVertexPoint
end
#print axioms CycleQ2LiteralThreefoldVertexPoint.seed_chart_within
