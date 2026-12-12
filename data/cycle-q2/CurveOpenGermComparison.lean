import Proposal.CurveGenericSections

/-!
# Function-field comparison for an actual open immersion of curves

The original open-immersion section isomorphism identifies source sections
with sections on their image. Composing its inverse with the original germ
gives a map to the target curve's same function field. The comparison with
the native section pullback is proved before passing to exterior forms.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveOpenGermComparison

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ X) [IsOpenImmersion j]

instance imageNonempty (W : Y.Opens) [Nonempty W] : Nonempty (j ''ᵁ W) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  exact ⟨⟨j w.val, ⟨w.val, w.property, rfl⟩⟩⟩

/-- The actual open-immersion section isomorphism with its structural scalars. -/
def imageSections (W : Y.Opens) :
    Sec s (j ''ᵁ W) ≃ₐ[k] Sec (j ≫ s) W :=
  AlgEquiv.ofBijective
    (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl
      (Scheme.Hom.preimage_image_eq j W).ge) (by
        change Function.Bijective (j.appLE (j ''ᵁ W) W (Scheme.Hom.preimage_image_eq j W).ge)
        rw [← Scheme.Hom.appIso_hom']
        exact ConcreteCategory.bijective_of_isIso _)

theorem imageSections_apply (W : Y.Opens) (a : Sec s (j ''ᵁ W)) :
    imageSections s j W a = (j.appIso W).hom a := by
  change j.appLE (j ''ᵁ W) W (Scheme.Hom.preimage_image_eq j W).ge a = _
  rw [← Scheme.Hom.appIso_hom']

theorem imageSections_symm_apply (W : Y.Opens) (a : Sec (j ≫ s) W) :
    (imageSections s j W).symm a = (j.appIso W).inv a := by
  apply (imageSections s j W).injective
  rw [AlgEquiv.apply_symm_apply]
  let a' : Γ(Y,W) := a
  exact ((imageSections_apply s j W ((j.appIso W).inv a')).trans
    (ConcreteCategory.congr_hom (j.appIso W).inv_hom_id a')).symm

/-- Source sections viewed in the same actual function field as target sections. -/
def toTargetField (W : Y.Opens) [Nonempty W] :
    Sec (j ≫ s) W →ₐ[k] GenericField s :=
  (toField s (j ''ᵁ W)).comp (imageSections s j W).symm.toAlgHom

theorem toTargetField_pullback {U : X.Opens} [Nonempty U]
    {W : Y.Opens} [Nonempty W] (h : W ≤ j ⁻¹ᵁ U) :
    (toTargetField s j W).comp
      (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl h) = toField s U := by
  ext a
  change toField s (j ''ᵁ W)
    ((imageSections s j W).symm (secPullback (f := j) rfl h a)) = toField s U a
  rw [imageSections_symm_apply]
  let hWU : j ''ᵁ W ≤ U := (j.image_mono h).trans
    (j.image_preimage_eq_opensRange_inf U ▸ inf_le_right)
  have he : (j.appIso W).inv (j.appLE U W h a) =
      X.presheaf.map (homOfLE hWU).op a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_appIso_inv j h) a
  change X.germToFunctionField (j ''ᵁ W) ((j.appIso W).inv (j.appLE U W h a)) =
    X.germToFunctionField U a
  rw [he]
  exact germ_restrict s hWU a

theorem deRhamMap_pullback {U : X.Opens} [Nonempty U]
    {W : Y.Opens} [Nonempty W] (h : W ≤ j ⁻¹ᵁ U) (p : ℕ)
    (ω : deRhamSec s U p) :
    deRhamMap (toTargetField s j W) p
      (deRhamMap (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl h) p ω) =
        formsToField s U p ω := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, toTargetField_pullback]
  rfl

end CycleQ2CurveOpenGermComparison
end

#print axioms CycleQ2CurveOpenGermComparison.toTargetField_pullback
#print axioms CycleQ2CurveOpenGermComparison.deRhamMap_pullback
