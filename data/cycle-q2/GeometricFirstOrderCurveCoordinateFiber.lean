import Proposal.GeometricFirstOrderCurveCharts
import Proposal.GeometricFirstOrderCurveSeedFiber
import Proposal.GeometricRelativeCurveSeedChart
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The closed marked curve and its first-order thickening have the same
points and coordinate opens. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section

namespace CycleQ2LiteralAbelJacobiEvaluationFiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceFirstOrder CycleQ2FirstOrderNeighborhood CycleQ2FirstOrderCurve
  CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderCurveCharts CycleQ2RelativeCurveSeedChart
  CycleQ2SpecializedCurveCoordinateChart CycleQ2IncidencePolynomialJacobianBinding

private abbrev seedPt := seedPoint (57 : ℂ) Complex.I

private instance : IsClosedImmersion firstOrderClosedPoint :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩)

private instance : Surjective firstOrderClosedPoint :=
  ⟨fun x => ⟨default, (firstOrderPoint_eq_closedPoint x).symm⟩⟩

variable (t : Fin 3 → ℂ)

instance : IsClosedImmersion (seedCurveToFirstOrderCurve t) := by
  rw [← firstOrderCurveSeedFiberIso_hom_snd]
  infer_instance

instance : Surjective (seedCurveToFirstOrderCurve t) := by
  rw [← firstOrderCurveSeedFiberIso_hom_snd]
  infer_instance

/-- The seed inclusion induces a homeomorphism on underlying spaces. -/
theorem seed_germ_homeomorph : IsHomeomorph (seedCurveToFirstOrderCurve t) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(seedCurveToFirstOrderCurve t).isClosedEmbedding.isEmbedding, (seedCurveToFirstOrderCurve t).surjective⟩

theorem germ_preimage_coordinate (i : Fin 4) :
    seedCurveToFirstOrderCurve t ⁻¹ᵁ firstOrderCurveCoordinateOpen t i = specializedCoordinatePatch seedPt t i := by
  rw [firstOrderCurveCoordinateOpen, firstOrderChartToCurve_opensRange,
    ← Scheme.Hom.comp_preimage, seedCurveToFirstOrderCurve_original, seedCurveToRelative_preimage_coordinatePatch]

end CycleQ2LiteralAbelJacobiEvaluationFiber
end

#print axioms CycleQ2LiteralAbelJacobiEvaluationFiber.seed_germ_homeomorph
#print axioms CycleQ2LiteralAbelJacobiEvaluationFiber.germ_preimage_coordinate
