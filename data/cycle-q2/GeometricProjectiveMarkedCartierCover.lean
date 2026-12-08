import Proposal.GeometricProjectiveCartierSheaf
import Proposal.GeometricMarkedGermComparison

/-! Coverage of the marked Cartier and gradient atlas on the entire projective
first-order surface. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ProjectiveMarkedCartierCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CycleQ2ProjectiveColumnFaces CycleQ2ProjectiveCartierSpecialization
  CycleQ2FirstOrderSurface CycleQ2GeometricHodgeThreefoldIncidence
  CycleQ2LiteralIncidenceCylinderMap CycleQ2LiteralIncidenceTimeCurve
  CycleQ2LiteralAmbientCylinder CycleQ2IncidenceEtaleParameter CycleQ2IncidenceTimeCurve
open CycleQ2RelativeColumn (markedIndex markedIndex_patch markedToProjective)

private def toUniversal := firstOrderSurfaceToSurface ≫ ambient ≫ (nativeIso universalPoint).hom

private theorem square : markedBase ≫ seedSextic = toUniversal ≫ universalAmbientToBase := by
  have hm : seedSextic = Spec.map (CommRingCat.ofHom mark) := by
    rw [seedSextic, seedPointMorphism, parameterToSextics, ← Spec.map_comp]
    rfl
  rw [hm, ← over_coefficients]
  symm
  change (_ ≫ _ ≫ (nativeIso universalPoint).hom) ≫ _ = _
  simp only [Category.assoc, universalAmbientToBase, nativeIso_overBase]
  rfl

private def fixed := pullback.lift markedBase toUniversal square
private def toMarked := fixed ≫ fixedIso.hom

private theorem factor : toMarked ≫ markedToProjective = firstOrderSurfaceToSurface ≫ ambient := by
  simp only [toMarked, markedToProjective, Category.assoc, Iso.hom_inv_id_assoc,
    fixed, pullback.lift_snd_assoc, toUniversal, Iso.hom_inv_id, Category.comp_id]

/-- Every point of the marked scheme lies in a product chart, including the
nilpotent thickening along the time direction. -/
theorem markedAtlas_cover : iSup markedAtlas = ⊤ := by
  change (⨆ i, firstOrderSurfaceToSurface ⁻¹ᵁ atlas i) = ⊤
  rw [← Scheme.Hom.preimage_iSup, atlas_union, Scheme.Hom.preimage_iSup]
  have h := toMarked.iSup_preimage_eq_top CycleQ2MarkedGradientCover.cover
  apply top_unique
  rw [← h]
  apply iSup_le
  intro v
  rw [← markedIndex_patch, ← Scheme.Hom.comp_preimage, factor, Scheme.Hom.comp_preimage]
  exact le_iSup (fun j => firstOrderSurfaceToSurface ⁻¹ᵁ ambient ⁻¹ᵁ CycleQ2RelativeColumn.patch φ j) (markedIndex v)

open CycleQ2ProjectiveCartierSheaf

local instance (X : Scheme.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

/-- The specialized projective Cartier faces in the derived cohomology
of absolute three-forms on the full marked first-order surface. -/
def markedSheafClass : absoluteThreeForms.H' 2 ⊤ := classOn markedAtlas_cover

/-- Detection on the thickening implies nonvanishing on the moving atlas
before passing to the generic coefficient field. -/
theorem moving_ne_zero_of_marked (h : markedSheafClass ≠ 0) : cartierClass ≠ 0 :=
  fun hz => h (zero_of_moving_zero markedAtlas_cover hz)

end CycleQ2ProjectiveMarkedCartierCover
end
#print axioms CycleQ2ProjectiveMarkedCartierCover.markedAtlas_cover
#print axioms CycleQ2ProjectiveMarkedCartierCover.markedSheafClass
#print axioms CycleQ2ProjectiveMarkedCartierCover.moving_ne_zero_of_marked
