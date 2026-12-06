import Proposal.GeometricGenericPatchChartBinding
import Proposal.GeometricGenericDoublePoleCover
import Proposal.GeometricNativeChartPolynomialValue
/-! # The localized residue patch in the global weighted gradient cover -/

noncomputable section

namespace CycleQ2GenericProjectiveChart

open AlgebraicGeometry CategoryTheory
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2NormalWeightedCotangent (A Cubic cubicIso)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2NativeResidueOffGraph (patchInclusion)
open CycleQ2NativeFrameResidue (spatialNormal)
open CycleQ2GenericDoublePoleAtlas
open CycleQ2WeightedChartTransition
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeEuler (chartMap F)

/-- The global gradient cover element with frame x₀=1 and normal partial in x₁. -/
def firstSpatialPatch : Fin 16 := indices.symm (0,0)

theorem affinePoint_le_firstSpatialPatch (g : A) :
    (⊤ : (Spec (CommRingCat.of (Patch (g * spatialNormal)))).Opens) ≤
      affinePoint coeff 0 (toLocalPatch (g * spatialNormal)) ⁻¹ᵁ gradientPatch firstSpatialPatch := by
  have hu : IsUnit (algebraMap A (Patch (g * spatialNormal)) spatialNormal) := by
    have h : IsUnit (algebraMap A (Patch (g * spatialNormal)) (g * spatialNormal)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hx : IsUnit ((toLocalPatch (g * spatialNormal))
      (chartMap coeff 0 (MvPolynomial.pderiv 0 (F coeff 0)))) :=
    (congrArg IsUnit (CycleQ2NativeChartPolynomialValue.spatial_normal_eq g)).mpr hu
  rw [gradientPatch, firstSpatialPatch, Equiv.apply_symm_apply]
  exact affinePoint_le_gradient coeff 0 _ 0 hx

theorem patchInclusion_le_firstSpatialPatch (g : A) :
    ⊤ ≤ patchInclusion (g * spatialNormal) ⁻¹ᵁ nativeGradientCover.open_ firstSpatialPatch := by
  rw [← affinePoint_toLocalPatch, Scheme.Hom.comp_preimage, nativeGradientCover_preimage]
  exact affinePoint_le_firstSpatialPatch g

end CycleQ2GenericProjectiveChart

#print axioms CycleQ2GenericProjectiveChart.patchInclusion_le_firstSpatialPatch
