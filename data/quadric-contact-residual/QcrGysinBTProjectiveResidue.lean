import Proposal.QcrGysinBTClosing

/-!
# Projective residue comparison: support models and scalar normalization

This module supplies the concrete two-chart support model and the scalar
normalization argument for the `(2, 10)` Künneth contraction.

The geometric normal-residue functional has not yet been constructed here.
In particular, the scalar-functional lemmas below do not assert that a supported
residue calculation factors through the scalar top cohomology of projective space.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinalGlue QcrGysinBTClosing
open QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)

namespace QcrGysinBTProjectiveResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision
attribute [local irreducible] projectiveExcisionTrace

/-- The exact complement immersion used in the frozen excision support group. -/
abbrev projectionComplementImmersion :=
  ambientP5L.homOfLE
    (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
      projectiveProjectionNeighbourhood)

/-- Structure map on the projection neighbourhood, with its original dependent terms. -/
abbrev projectionStructure := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L

/-- The complement structure map is the restriction of the ambient structure map. -/
theorem projectionComplement_over :
    projectionComplementImmersion ≫ projectionStructure =
      (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood).ι ≫
        sAmbientP5L := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- A finite affine complement cover subordinate to the actual two projection charts. -/
private theorem projectionComplementRefinement :
    ∃ (V : FinAffineCover
        (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood).toScheme)
      (rho : Fin V.m → Fin projectiveProjectionCover.m),
      ∀ i, V.open_ i ≤
        projectionComplementImmersion ⁻¹ᵁ projectiveProjectionCover.open_ (rho i) :=
  FinAffineCover.exists_refining_preimage
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood))
    projectionComplementImmersion projectiveProjectionCover

/-- Chosen finite affine refinement on the complement; no change of the ambient cover. -/
def projectionComplementCover : FinAffineCover
    (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood).toScheme :=
  projectionComplementRefinement.choose

/-- Each complement chart is assigned to one of the two projection charts. -/
def projectionComplementIndex :
    Fin projectionComplementCover.m → Fin projectiveProjectionCover.m :=
  projectionComplementRefinement.choose_spec.choose

theorem projectionComplementIndex_le (i : Fin projectionComplementCover.m) :
    projectionComplementCover.open_ i ≤ projectionComplementImmersion ⁻¹ᵁ
      projectiveProjectionCover.open_ (projectionComplementIndex i) :=
  projectionComplementRefinement.choose_spec.choose_spec i

/-- The supported mapping fiber retains both the ambient and complement coordinates. -/
def projectionSupportComplex : KComplex GenericField :=
  supportComplex projectionComplement_over projectiveProjectionCover
    projectionComplementCover projectionComplementIndex projectionComplementIndex_le

/-- Transport from the explicit two-chart support complex to the frozen support group. -/
def projectionSupportEquiv : projectionSupportComplex.H 12 ≃ₗ[GenericField]
    ExcisionSupport :=
  H_dR_support_equiv projectionComplement_over
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood))
    projectiveProjectionCover projectionComplementCover
    projectionComplementIndex projectionComplementIndex_le 12

/-- A closed supported cochain on the projection charts, including its primitive. -/
def projectionSupportClass (z : projectionSupportComplex.obj 12)
    (hz : projectionSupportComplex.d 12 z = 0) : ExcisionSupport :=
  projectionSupportEquiv (projectionSupportComplex.mkH 12 z hz)

/-- Every frozen supported class admits a representative on these actual charts. -/
theorem exists_projectionSupportClass (z : ExcisionSupport) :
    ∃ (w : projectionSupportComplex.obj 12)
      (hw : projectionSupportComplex.d 12 w = 0),
      projectionSupportClass w hw = z := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective
    (projectionSupportComplex.boundariesInCycles 12) (projectionSupportEquiv.symm z)
  refine ⟨w.1, w.2, ?_⟩
  exact (congrArg projectionSupportEquiv hw).trans
    (projectionSupportEquiv.apply_symm_apply z)

/-- Top projective cohomology is generated by the normalized coordinate-flag class. -/
theorem eq_traceP5_smul_flag (z : H_dR sP5 hP5 10) :
    z = traceP5 z • traceP5.symm 1 := by
  apply traceP5.injective
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- A scalar functional is determined by its value on one coordinate-flag class. -/
theorem scalarFunctional_eq_mul_traceP5
    (tau : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField)
    (z : H_dR sP5 hP5 10) :
    tau z = tau (traceP5.symm 1) * traceP5 z := by
  simpa only [map_smul, smul_eq_mul, mul_comm] using
    congrArg tau (eq_traceP5_smul_flag z)

/-- Nonvanishing on that single class supplies one unit for every top class. -/
theorem exists_unit_traceP5_eq_scalarFunctional
    (tau : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField)
    (hne : tau (traceP5.symm 1) ≠ 0) :
    ∃ c : GenericFieldˣ, ∀ z : H_dR sP5 hP5 10,
      traceP5 z = (c : GenericField) * tau z := by
  refine ⟨(Units.mk0 _ hne)⁻¹, fun z ↦ ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0,
    scalarFunctional_eq_mul_traceP5 tau z, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Scalar normalization commutes with the full `(2, 10)` Künneth contraction.
This uses no dimension assertion about the target `H²(P)`. -/
theorem kunnethPushforward_scalarFunctional
    (tau : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 tau =
      tau (traceP5.symm 1) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
          traceP5.toLinearMap := by
  have ht : tau = tau (traceP5.symm 1) • traceP5.toLinearMap :=
    LinearMap.ext (scalarFunctional_eq_mul_traceP5 tau)
  conv_lhs => rw [ht]
  simp only [kunnethPushforward, LinearMap.lTensor_smul, LinearMap.comp_smul,
    LinearMap.smul_comp]

/-- Equality of supported representatives is exactly equality modulo total boundaries. -/
theorem projectionSupportClass_eq_iff (z w : projectionSupportComplex.obj 12)
    (hz : projectionSupportComplex.d 12 z = 0)
    (hw : projectionSupportComplex.d 12 w = 0) :
    projectionSupportClass z hz = projectionSupportClass w hw ↔
      z - w ∈ projectionSupportComplex.boundaries 12 := by
  change projectionSupportEquiv _ = projectionSupportEquiv _ ↔ _
  rw [projectionSupportEquiv.injective.eq_iff,
    projectionSupportComplex.mkH_eq_mkH_iff]

/-- The same normalization unit applies after Künneth contraction to `H²(P)`. -/
theorem exists_unit_kunnethPushforward_eq_scalarFunctional
    (tau : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField)
    (hne : tau (traceP5.symm 1) ≠ 0) :
    ∃ c : GenericFieldˣ,
      kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
        traceP5.toLinearMap =
      (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 tau := by
  refine ⟨(Units.mk0 _ hne)⁻¹, ?_⟩
  simp only [kunnethPushforward_scalarFunctional tau, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Forgetting support on a representative projects to its ambient coordinate.
The complement coordinate remains part of the supported representative. -/
theorem projectionSupportClass_forget (z : projectionSupportComplex.obj 12)
    (hz : projectionSupportComplex.d 12 z = 0) :
    H_dR_support_to_H_dR projectionComplement_over
      (hProjectiveOpen projectiveProjectionNeighbourhood)
      (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood))
      12 (projectionSupportClass z hz) =
    H_dR_equiv projectionStructure (hProjectiveOpen projectiveProjectionNeighbourhood)
      projectiveProjectionCover 12
      ((cechDeRhamComplex projectionStructure projectiveProjectionCover).mkH 12 z.1
        (congrArg Prod.fst hz)) := by
  exact H_dR_support_to_H_dR_equiv projectionComplement_over
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood))
    projectiveProjectionCover projectionComplementCover
    projectionComplementIndex projectionComplementIndex_le 12
    (projectionSupportComplex.mkH 12 z hz)

/-- Scalar normalization also holds on the exact frozen excision support group.
The right side is a scalar Künneth pushforward, not a constructed normal residue. -/
theorem exists_unit_projectiveExcisionTrace_eq_scalarFunctional
    (tau : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField)
    (hne : tau (traceP5.symm 1) ≠ 0) :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 tau
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) := by
  obtain ⟨c, hc⟩ := exists_unit_kunnethPushforward_eq_scalarFunctional tau hne
  refine ⟨c, fun z ↦ ?_⟩
  simpa only [projectiveExcisionTrace, LinearMap.smul_apply] using
    LinearMap.congr_fun hc
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
        (sX := sAmbientP5L) rfl hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) 12
        ((projectiveCurveSupportExcision 12).symm z))

end QcrGysinBTProjectiveResidue
