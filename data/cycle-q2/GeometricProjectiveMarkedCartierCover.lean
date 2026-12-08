import Proposal.GeometricProjectiveCartierSheaf
import Proposal.GeometricMarkedNativeColumn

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

private theorem cover_through {X Y Z P : Scheme} (r : X ⟶ Y) (a : Y ⟶ P) (g : X ⟶ Z) (m : Z ⟶ P)
    (h : g ≫ m = r ≫ a) {I K L : Type} (A : I → Y.Opens) (U : K → P.Opens) (B : L → Z.Opens)
    (hA : iSup A = ⨆ k, a ⁻¹ᵁ U k) (hB : iSup B = ⊤) (ρ : L → K) (hm : ∀ v, m ⁻¹ᵁ U (ρ v) = B v) :
    (⨆ i, r ⁻¹ᵁ A i) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, hA, Scheme.Hom.preimage_iSup]
  apply top_unique
  rw [← g.iSup_preimage_eq_top hB]
  refine iSup_le fun v => ?_
  have e : g ⁻¹ᵁ B v = r ⁻¹ᵁ (a ⁻¹ᵁ U (ρ v)) :=
    (congrArg (fun W => g ⁻¹ᵁ W) (hm v).symm).trans (congrArg (fun f : X ⟶ P => f ⁻¹ᵁ U (ρ v)) h)
  exact e.le.trans (le_iSup (fun k => r ⁻¹ᵁ (a ⁻¹ᵁ U k)) (ρ v))

/-- Every point of the marked scheme lies in a product chart, including the
nilpotent thickening along the time direction. -/
theorem markedAtlas_cover : iSup markedAtlas = ⊤ :=
  cover_through firstOrderSurfaceToSurface ambient toMarked markedToProjective factor
    atlas (CycleQ2RelativeColumn.patch φ) CycleQ2MarkedGradientCover.patch atlas_union
    CycleQ2MarkedGradientCover.cover markedIndex markedIndex_patch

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
