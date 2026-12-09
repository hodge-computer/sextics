import Proposal.GeometricLiteralMovingResidueAdjunction
import Proposal.PencilMarkedResidueSections

/-!
# Affine numerator coordinates for the actual moving residue quotient

The existing numerator map is upgraded from injective to bijective on every
actual affine framed open.  The proof uses the actual internal Hom and the
already established affine vanishing of the canonical sheaf.

Development source: compilation and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualMovingResidueNumerators

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionSheafCurveBinding (curveIdeal)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2GeometricIntrinsicNormal (localLinearHomEvaluate)
open CycleQ2LiteralMovingResiduePole
open CycleQ2LiteralMovingResidueExact
open CycleQ2LiteralMovingResidueAdjunction
open CycleQ2LiteralMovingResidueFaces (frameEquation)

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
  {W : Surface.Opens} (j : FrameData W)

local instance canonicalSectionModule :
    Module Γ(Surface,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

/-- Evaluation on the actual local ideal generator recovers every pole. -/
theorem poleMap_surjective : Function.Surjective (poleMap t ht j) := by
  intro H
  let σ := localLinearHomEvaluate Surface.sheaf (curveIdeal t) CanonicalForms W H
    (frame t ht (j.restrict le_rfl) 1)
  refine ⟨σ, ?_⟩
  apply pole_ext_generator t ht (j.restrict le_rfl)
  change (poleOfNumerator t ht j σ).val.app (op (Over.mk (𝟙 W)))
    (frame t ht (j.restrict le_rfl) 1) = σ
  exact (poleOfNumerator_app_frame t ht j σ (Over.mk (𝟙 W)) 1).trans
    ((one_smul Γ(Surface,W)
      (CanonicalForms.val.map (𝟙 (op W)) σ : CanonicalForms.val.obj (op W))).trans
        (ConcreteCategory.congr_hom (CanonicalForms.val.presheaf.map_id (op W)) σ))

/-- On an affine framed open, every actual residue-quotient section has a numerator. -/
theorem numeratorToResidue_surjective (hW : IsAffineOpen W) :
    Function.Surjective (numeratorToResidue t ht j) := by
  letI := regular_mono t ht
  intro y
  obtain ⟨H, hH⟩ := CycleQ2PencilMarkedResidueSections.lift_section
    (regularInclusion t) j.chart W hW j.within y
  obtain ⟨σ, rfl⟩ := poleMap_surjective t ht j H
  refine ⟨(eqModule (M := CanonicalForms.val.obj (op W)) (frameEquation t j)).mkQ σ, ?_⟩
  exact (numeratorToResidue_mk t ht j σ).trans hH

/-- The genuine Cartier numerator quotient computes the sheaf quotient on this affine open. -/
def numeratorResidueEquiv (hW : IsAffineOpen W) :
    Numerators (M := CanonicalForms.val.obj (op W)) (frameEquation t j) ≃+
      (residueQuotient t).obj.obj (op W) :=
  AddEquiv.ofBijective (numeratorToResidue t ht j)
    ⟨numeratorToResidue_injective t ht j, numeratorToResidue_surjective t ht j hW⟩

end CycleQ2ActualMovingResidueNumerators
end

#print axioms CycleQ2ActualMovingResidueNumerators.poleMap_surjective
#print axioms CycleQ2ActualMovingResidueNumerators.numeratorResidueEquiv
