import Proposal.GeometricIncidenceSexticModel
import Proposal.GeometricLiteralAmbientCylinder
import Proposal.GeometricLiteralAmbientCharts
import Proposal.GeometricHodgeThreefoldIncidence

/-! The inclusion of the fixed marked threefold in the projective coefficient
family. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2GeometricHodgeThreefoldIncidence (sexticEval nativeIso)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase universalPoint)
open CycleQ2LiteralAmbientCylinder (fixedIso)

abbrev coefficients := sexticEval universalPoint

/-- The marked threefold mapped into the projective coefficient family. -/
def markedToProjective := fixedIso.inv ≫ pullback.snd _ universalAmbientToBase ≫
  (nativeIso universalPoint).inv

end CycleQ2RelativeColumn
end

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2LiteralAmbientCylinder (fixedIso nativeToIncidence nativeToUniversal)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeOpen nativeIso_preimage)
open CycleQ2LiteralIncidenceCylinderMap (universalPoint universalAmbientToBase)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2LiteralAmbientCharts (fixedOpen)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem universal_preimage (i : Fin 4) :
    (CycleQ2ThreefoldCoefficientMap.morphism CycleQ2LiteralAmbientCylinder.sexticEval
      universalPoint CycleQ2LiteralAmbientCylinder.point
      CycleQ2LiteralAmbientCylinder.sexticEquation_map) ⁻¹ᵁ nativeOpen universalPoint i =
      nativeOpen CycleQ2LiteralAmbientCylinder.point i := by
  rw [CycleQ2ThreefoldCoefficientMap.morphism, nativeOpen, Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen _)
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X i.castSucc)) = _
  rw [MvPolynomial.map_X]

private theorem incidence_preimage (i : Fin 4) :
    nativeToIncidence.hom ⁻¹ᵁ fixedOpen i = nativeOpen CycleQ2LiteralAmbientCylinder.point i := by
  rw [fixedOpen, ← Scheme.Hom.comp_preimage, CycleQ2LiteralAmbientCylinder.nativeToIncidence_snd]
  change Proj.map _ _ ⁻¹ᵁ Proj.basicOpen _ _ = _
  rw [Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen _)
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X i.castSucc)) = _
  rw [MvPolynomial.map_X]

private theorem cancel_iso_preimage {X Y : Scheme} (e : X ≅ Y) (U V : Y.Opens)
    (h : e.hom ⁻¹ᵁ U = e.hom ⁻¹ᵁ V) : U = V := by
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using
    congrArg (fun W => e.inv ⁻¹ᵁ W) h

/-- The specialization used in the marked trace pulls every projective
weight-one chart back to the corresponding original incidence chart. -/
theorem marked_chart_preimage (i : Fin 4) :
    markedToProjective ⁻¹ᵁ coordinateOpen coefficients i = fixedOpen i := by
  have e := nativeIso_preimage universalPoint i
  change _ ⁻¹ᵁ nativeOpen universalPoint i = coordinateOpen coefficients i at e
  have h : nativeToIncidence.hom ⁻¹ᵁ (markedToProjective ⁻¹ᵁ coordinateOpen coefficients i) =
      nativeToIncidence.hom ⁻¹ᵁ fixedOpen i := by
    rw [incidence_preimage, ← e, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    unfold markedToProjective fixedIso
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id, CycleQ2LiteralAmbientCylinder.nativeToUniversal_snd]
    exact universal_preimage i
  exact cancel_iso_preimage nativeToIncidence _ _ h

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.marked_chart_preimage
end
