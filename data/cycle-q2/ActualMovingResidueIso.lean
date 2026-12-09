import Proposal.ActualMovingAdjunction
import Proposal.GeometricLiteralMovingResidueCurve
import Proposal.ModuleCokernelScalars

/-!
# The original moving curve residue isomorphism

The basis refines the genuine full augmented surface cover and the actual
moving Cartier pivot basis. The native local adjunction maps are bijective
on that basis, so the original glued additive sheaf morphism is an
isomorphism. No reference-curve normal-patch cover is substituted.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2ActualMovingResidueIso

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2SeedProjectiveImageCocycle (Surface)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2FullSurfaceResidueCover (PatchIndex patchOpen patchOpen_cover)
open CycleQ2LiteralMovingResidueBasis (FramedAffine isBasis_framedAffine)
open CycleQ2LiteralMovingResidueAdjunction (curveAdjunction)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame
open CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralMovingResidueExact (residueQuotient)
open CycleQ2GeometricSectionDifferentials (toSheaf)
open CycleQ2AffineOpenOrdinaryDifferentials (toSheaf_bijective_of_isAffineOpen)
open CycleQ2LiteralAbelJacobiSeedLift (SeedMinorCover)

attribute [local instance] AffineFrame.surfaceAlgebra AffineFrame.curveAlgebra

/-- An actual affine pivot open lying in one of the full augmented patches. -/
structure AugmentedAffine where
  framed : FramedAffine
  patch : PatchIndex
  within : framed.carrier ≤ patchOpen patch

abbrev AugmentedAffine.carrier (A : AugmentedAffine) : Surface.Opens := A.framed.carrier

/-- Refining the Cartier basis by the published full cover still gives a basis. -/
theorem augmentedAffine_isBasis : Opens.IsBasis (Set.range AugmentedAffine.carrier) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  have hc : x ∈ ⨆ a : PatchIndex, patchOpen a := by
    rw [patchOpen_cover]
    trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hc
  obtain ⟨W, ⟨A, rfl⟩, hxA, hAU⟩ :=
    Opens.isBasis_iff_nbhd.mp isBasis_framedAffine
      (show x ∈ U ⊓ patchOpen a from ⟨hx, ha⟩)
  let B : AugmentedAffine := ⟨A, a, hAU.trans inf_le_right⟩
  exact ⟨A.carrier, ⟨B, rfl⟩, hxA, hAU.trans inf_le_left⟩

/-- The unchanged global residue map is bijective on every refined basis open. -/
theorem curveResidue_basis_bijective (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) (A : AugmentedAffine) :
    Function.Bijective ((curveResidue t ht).hom.app (op A.carrier)) := by
  let T := toSheaf (Curve t).sheaf (curveCoefficient t)
    ((curveToSurface t) ⁻¹ᵁ A.carrier)
  have hT : Function.Bijective T :=
    toSheaf_bijective_of_isAffineOpen (curveCoefficient t) _
      (A.framed.affine.preimage (curveToSurface t))
  apply (Function.Bijective.of_comp_iff ((curveResidue t ht).hom.app (op A.carrier)) hT).mp
  have h : ((curveResidue t ht).hom.app (op A.carrier)) ∘ T =
      curveAdjunction A.framed.affine t ht A.framed.frame :=
    funext (curveResidue_basis t ht A.framed)
  rw [h]
  exact CycleQ2ActualMovingAdjunction.curveAdjunction_bijective t ht hs A.framed.frame
    A.patch.1 A.patch.2.1 A.patch.2.2 A.within A.framed.affine

/-- The original glued curve residue morphism is an actual sheaf isomorphism. -/
theorem curveResidue_isIso (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) : IsIso (curveResidue t ht) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis augmentedAffine_isBasis
  intro A
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (curveResidue_basis_bijective t ht hs A)

/-- The isomorphism retains the original native residue map as its forward map. -/
def curveResidueIso (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (hs : SeedMinorCover t) : imageCurveForms t ≅ residueQuotient t := by
  letI := curveResidue_isIso t ht hs
  exact asIso (curveResidue t ht)

section StructuralScalars

open CategoryTheory.Limits
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricSheafCohomologyScalar (scalarEnd)
open CycleQ2LiteralNativeDifferentialSections (globalCoefficient DifferentialSheaf)
open CycleQ2LiteralNativeChernCocycle (differentialAddSheaf)
open CycleQ2LiteralMovingResidueFaces (OneForms poleNumerator)
open CycleQ2LiteralMovingResiduePole (PoleForms poleOfNumerator pole_ext
  poleOfNumerator_app_frame)
open CycleQ2LiteralMovingResidueBoundary (lift)
open CycleQ2LiteralMovingResidueGluing (surfaceResidue surfaceResidue_basis
  framedResidue framedResidue_apply)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)

local instance canonicalSectionModule (W : Surface.Opens) :
    Module Γ(Surface,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

local instance surfaceOneFormModule (W : Surface.Opens) :
    Module Γ(Surface,W) (OneForms W) :=
  (DifferentialSheaf.val.obj (op W)).isModule

local instance poleSectionModule (t : Fin 3 → ℂ) (W : Surface.Opens) :
    Module Γ(Surface,W) ((PoleForms t).val.obj (op W)) :=
  ((PoleForms t).val.obj (op W)).isModule

local instance curveOneFormModule (t : Fin 3 → ℂ) (W : Surface.Opens) :
    Module (CurveRing t W)
      ((curveDifferentials t).val.obj (op ((curveToSurface t) ⁻¹ᵁ W))) :=
  ((curveDifferentials t).val.obj (op ((curveToSurface t) ⁻¹ᵁ W))).isModule

private abbrev regularMap (t : Fin 3 → ℂ) :=
  CycleQ2LocalHomFrame.idealRegularInclusion (curveToSurface t) CanonicalForms

/-- Structural multiplication on the unchanged additive residue cokernel. -/
def residueScalarEnd (t : Fin 3 → ℂ) (z : ℂ) :
    residueQuotient t ⟶ residueQuotient t :=
  CycleQ2ModuleCokernelScalars.scalarEnd Surface.sheaf globalCoefficient (regularMap t) z

/-- Structural multiplication on actual surface differential sections. -/
def surfaceScalarEnd (z : ℂ) : differentialAddSheaf ⟶ differentialAddSheaf :=
  scalarEnd Surface.sheaf globalCoefficient DifferentialSheaf z

/-- Pushforward of structural multiplication on the actual curve differentials. -/
def curveScalarEnd (t : Fin 3 → ℂ) (z : ℂ) :
    imageCurveForms t ⟶ imageCurveForms t :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (curveToSurface t).base).map
    (scalarEnd (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) z)

/-- The original local pole construction is linear over the actual section ring. -/
theorem poleOfNumerator_smul (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    {W : Surface.Opens} (j : CycleQ2SeedSectionDivisorTransitions.FrameData W)
    (a : Γ(Surface,W)) (σ : CanonicalForms.val.obj (op W)) :
    poleOfNumerator t ht j (a • σ) = a • poleOfNumerator t ht j σ := by
  apply pole_ext t ht j
  intro V
  rw [poleOfNumerator_app_frame,
    CycleQ2GeometricIntrinsicNormal.localLinearHom_smul_app,
    poleOfNumerator_app_frame, one_smul, one_smul]
  exact CanonicalForms.val.map_smul V.hom.op a σ

private theorem lift_smul (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    {W : Surface.Opens} (j : CycleQ2SeedSectionDivisorTransitions.FrameData W)
    (a : Γ(Surface,W)) (β : OneForms W) :
    lift t ht j (a • β) = a • lift t ht j β := by
  change poleOfNumerator t ht j
    (CycleQ2LiteralMovingResidueAdjunction.numeratorLinear t j (a • β)) =
      a • poleOfNumerator t ht j
        (CycleQ2LiteralMovingResidueAdjunction.numeratorLinear t j β)
  rw [map_smul, poleOfNumerator_smul]

private theorem framedResidue_scalar (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    {W : Surface.Opens} (j : CycleQ2SeedSectionDivisorTransitions.FrameData W)
    (z : ℂ) (β : OneForms W) :
    framedResidue t ht j (coefficientOn Surface.sheaf globalCoefficient W z • β) =
      (residueScalarEnd t z).hom.app (op W) (framedResidue t ht j β) := by
  have h := congrArg (fun q :
      CycleQ2GeometricModuleLocalIso.addSheaf (PoleForms t) ⟶ residueQuotient t =>
        q.hom.app (op W) (lift t ht j β))
    (CycleQ2ModuleCokernelScalars.projection_scalar
      Surface.sheaf globalCoefficient (regularMap t) z)
  rw [framedResidue_apply, framedResidue_apply, lift_smul]
  exact h.symm

/-- The published surface residue morphism commutes with structural scalars. -/
theorem surfaceResidue_scalar (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)
    (z : ℂ) :
    surfaceScalarEnd z ≫ surfaceResidue t ht =
      surfaceResidue t ht ≫ residueScalarEnd t z := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ (residueQuotient t) isBasis_framedAffine
  intro A
  apply ConcreteCategory.hom_ext
  intro β
  change (surfaceResidue t ht).hom.app (op A.carrier)
      (coefficientOn Surface.sheaf globalCoefficient A.carrier z • β) =
    (residueScalarEnd t z).hom.app (op A.carrier)
      ((surfaceResidue t ht).hom.app (op A.carrier) β)
  rw [surfaceResidue_basis, surfaceResidue_basis]
  exact framedResidue_scalar t ht A.frame z β

/-- Scheme-theoretic pullback uses the same complex coefficients on both schemes. -/
theorem pullbackForms_scalar (t : Fin 3 → ℂ) (z : ℂ) :
    surfaceScalarEnd z ≫ pullbackForms t = pullbackForms t ≫ curveScalarEnd t z := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  intro O
  apply ConcreteCategory.hom_ext
  intro β
  let F := CycleQ2GeometricSchemeDifferentialMap.schemeDifferentialMap
    (curveToSurface t) (curveCoefficient t) globalCoefficient
      (fun _ c => curveMap_constants t c)
  have h := (F.val.app O).hom.map_smul
    (coefficientOn Surface.sheaf globalCoefficient O.unop z) β
  change (pullbackForms t).hom.app O
      (coefficientOn Surface.sheaf globalCoefficient O.unop z • β) =
    (curveToSurface t).app O.unop
        (coefficientOn Surface.sheaf globalCoefficient O.unop z) •
      ((pullbackForms t).hom.app O β) at h
  change (pullbackForms t).hom.app O
      (coefficientOn Surface.sheaf globalCoefficient O.unop z • β) =
    coefficientOn (Curve t).sheaf (curveCoefficient t)
      ((curveToSurface t) ⁻¹ᵁ O.unop) z • ((pullbackForms t).hom.app O β)
  exact h.trans (congrArg (fun a : CurveRing t O.unop =>
    a • ((pullbackForms t).hom.app O β))
      (CycleQ2GeometricAffineChartSections.coefficientOn_app (curveToSurface t)
        CycleQ2ActualSurfaceOrdinaryFrames.structural O.unop z))

/-- The original curve residue morphism respects the native coefficient action;
no scalar structure is transported through an additive inverse. -/
theorem curveResidue_scalar (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) (z : ℂ) :
    curveScalarEnd t z ≫ curveResidue t ht =
      curveResidue t ht ≫ residueScalarEnd t z := by
  have h : pullbackForms t ≫ (curveScalarEnd t z ≫ curveResidue t ht) =
      pullbackForms t ≫ (curveResidue t ht ≫ residueScalarEnd t z) := by
    calc
      _ = (pullbackForms t ≫ curveScalarEnd t z) ≫ curveResidue t ht :=
        (Category.assoc _ _ _).symm
      _ = (surfaceScalarEnd z ≫ pullbackForms t) ≫ curveResidue t ht :=
        congrArg (fun q => q ≫ curveResidue t ht) (pullbackForms_scalar t z).symm
      _ = surfaceScalarEnd z ≫ surfaceResidue t ht := by
        rw [Category.assoc, pullbackForms_curveResidue]
      _ = surfaceResidue t ht ≫ residueScalarEnd t z := surfaceResidue_scalar t ht z
      _ = _ := by rw [← pullbackForms_curveResidue, Category.assoc]
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ (residueQuotient t) isBasis_framedAffine
  intro A
  apply ConcreteCategory.hom_ext
  intro ω
  obtain ⟨β, rfl⟩ := pullbackForms_surjective t A ω
  exact congrArg (fun q : differentialAddSheaf ⟶ residueQuotient t =>
    q.hom.app (op A.carrier) β) h

end StructuralScalars

end CycleQ2ActualMovingResidueIso
end

#print axioms CycleQ2ActualMovingResidueIso.augmentedAffine_isBasis
#print axioms CycleQ2ActualMovingResidueIso.curveResidue_isIso

#print axioms CycleQ2ActualMovingResidueIso.curveResidue_scalar
