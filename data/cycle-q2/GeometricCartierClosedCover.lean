import Proposal.GeometricCartierEdgeDivisor
import Proposal.GeometricFirstOrderCurveCoordinateFiber
import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricLiteralMovingDivisorCover

/-! The common vertices on the marked surface pair a moving projective chart
with a native Cartier chart. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierCommonCover

open AlgebraicGeometry CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization
  CycleQ2ProjectiveColumnFaces CycleQ2LiteralMovingDivisorChern CycleQ2SeedProjectiveImageCocycle

abbrev Index := Fin N × VertexIndex

def closedOpen (i : Index) : Surface.Opens := signedInclusion ⁻¹ᵁ markedAtlas i.1 ⊓ pivotCover i.2

theorem closedOpen_le_coordinate (i : Index) : closedOpen i ≤ CycleQ2SeedProjectiveImageCocycle.Patch i.2.1.2 :=
  (show closedOpen i ≤ CycleQ2LiteralNativeGaugeSections.cover i.2.1 from inf_le_right.trans inf_le_left).trans
    (cover_le_patch i.2.1)

end CycleQ2CartierCommonCover

namespace CycleQ2CartierCurveVelocity

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2FirstOrderSurface CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveCharts
  CycleQ2FirstOrderCurveSeedFiber CycleQ2CartierMarkedSurfaceFiber CycleQ2CartierEdgeDivisor
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2SpecializedCurveCoordinateChart
  CycleQ2SpecializedProjectiveCurve CycleQ2GeometricSurfaceAdjunction CycleQ2SeedProjectiveImageCocycle
open CycleQ2LiteralAbelJacobiEvaluationFiber (germ_preimage_coordinate)

private abbrev seedPt := seedPoint (57 : ℂ) Complex.I

/-- Pullback along the original closed marked divisor sends each surface coordinate
patch to the corresponding affine coordinate patch of the marked curve. -/
theorem markedDivisor_preimage_coordinate (t : Fin 3 → ℂ) (i : Fin 3) :
    (markedDivisor t) ⁻¹ᵁ Patch i = specializedCoordinatePatch seedPt t i.succ := by
  rw [markedDivisor, Scheme.Hom.comp_preimage, specializedCoordinatePatch_eq_preimage]
  apply congrArg (fun U => (specializedCurveToSurface seedPt t) ⁻¹ᵁ U)
  change Proj.map literalFromCartierGraded literalOriginal_irrelevant_le_map ⁻¹ᵁ
    Proj.basicOpen LiteralCartierGrade (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ) = _
  rw [Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen _) (literalFromCartierGraded_polynomial (X i.succ.castSucc))

variable (t : Fin 3 → ℂ) (O : firstOrderSurface.Opens)

abbrev germOpen := (firstOrderCurveToSurface t) ⁻¹ᵁ O
abbrev closedOpenOnCurve := (markedDivisor t) ⁻¹ᵁ (signedInclusion ⁻¹ᵁ O)

theorem closed_square : closedOpenOnCurve t O = (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) :=
  congrArg (fun g : specializedCurve seedPt t ⟶ firstOrderSurface => g ⁻¹ᵁ O) (markedDivisor_inclusion t)

/-- Containment in a coordinate patch on the closed surface determines
where the normalized velocity can be evaluated on the first-order curve. -/
theorem coordinate_of_patch (j : Fin 3) (h : signedInclusion ⁻¹ᵁ O ≤ CycleQ2SeedProjectiveImageCocycle.Patch j) :
    germOpen t O ≤ firstOrderCurveCoordinateOpen t j.succ := by
  have h₂ : closedOpenOnCurve t O ≤ (markedDivisor t) ⁻¹ᵁ
      CycleQ2SeedProjectiveImageCocycle.Patch j := (markedDivisor t).preimage_mono h
  rw [closed_square, markedDivisor_preimage_coordinate,
    ← germ_preimage_coordinate t j.succ] at h₂
  intro x hx
  obtain ⟨y, rfl⟩ := (seedCurveToFirstOrderCurve t).surjective x
  exact h₂ (show y ∈ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ (germOpen t O) from hx)

theorem on_coordinate (i : CycleQ2CartierCommonCover.Index) (h : signedInclusion ⁻¹ᵁ O ≤ CycleQ2CartierCommonCover.closedOpen i) :
    germOpen t O ≤ firstOrderCurveCoordinateOpen t i.2.1.2.succ :=
  coordinate_of_patch t O i.2.1.2 (h.trans (CycleQ2CartierCommonCover.closedOpen_le_coordinate i))

end CycleQ2CartierCurveVelocity
end

#print axioms CycleQ2CartierCommonCover.closedOpen_le_coordinate
#print axioms CycleQ2CartierCurveVelocity.on_coordinate
