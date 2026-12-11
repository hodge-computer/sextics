import Proposal.QcrGysinBTHodge
import Proposal.QcrGysinClassClosing

/-!
# QcrGysinBTStdSeal

Consolidated module combining: `QcrGysinBTFinalGlue`, `QcrGysinBTClosing`, `QcrGysinBTProjectiveResidue`, `QcrGysinBTStdResidue`, `QcrGysinBTStdData`, `QcrGysinBTStdSeal`.
-/

set_option autoImplicit false

section

/-!
# Supported projective trace factorization of the incidence correspondence

The hypersurface Gysin–Künneth compatibility identifies `correspondenceTrace` with
the projective supported trace of the supported cup product. Excision then expresses
this same functional on the actual two projection charts.

The comparison of this excised functional with finite differential trace followed
by Laurent residue is still a geometric obligation. No universal unit-normalized
curve-trace comparison is asserted here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

namespace QcrGysinBTFinalGlue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] projectiveCurveSupportExcision
attribute [local irreducible] projectiveDivisorRestrictionHom supportedDivisorGysin
attribute [local irreducible] H_dR_cup H_dR_support_cup_right kunnethPushforward
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv traceP5

/-- The frozen supported Gysin trace theorem, expressed using the concrete supported map. -/
private theorem projectiveSupportedTrace_with_class_cover
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z)) =
      kunnethPushforward ambientProductData hP QcrGysinClass.hX hAmbient 2 8
        QcrHypersurfaceBridge.traceX
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl
            hAmbient hUC 10 z) := by
  exact kunnethPushforward_traceP5_gysinX_L_support z

/-- Changing the cover witness explicitly avoids reducing the concrete ambient data. -/
theorem projectiveSupportedTrace_supportedDivisorGysin
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z)) =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8
        QcrHypersurfaceBridge.traceX
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl
            hAmbient hUC 10 z) := by
  exact (projectiveSupportedTrace_with_class_cover z).trans
    (congrArg (fun h : Nonempty (FinAffineCover QcrHypersurfaceBridge.genericX) ↦
      kunnethPushforward ambientProductData hP h hAmbient 2 8 QcrHypersurfaceBridge.traceX
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 z))
      (Subsingleton.elim QcrGysinClass.hX hX))

/-- The ambient trace of a supported cup class equals its supported projective trace. -/
theorem kunnethPushforward_supportedCup_eq_projectiveTrace
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (alpha : H_dR sX hX 4) :
    kunnethPushforward ambientProductData hP hX hAmbient 2 8 QcrHypersurfaceBridge.traceX
      (H_dR_cup sAmbientXL hAmbient 6 4
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupp)
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)) =
      kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
        (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
          hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
          (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
            (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
              gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))) := by
  have hf := H_dR_support_to_H_dR_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl
    hAmbient hUC 6 4 gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)
  exact (congrArg (kunnethPushforward ambientProductData hP hX hAmbient 2 8
    QcrHypersurfaceBridge.traceX) hf).symm.trans
      (projectiveSupportedTrace_supportedDivisorGysin
        (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
          gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha))).symm

/-- The projective trace transported to the actual two-chart support neighbourhood. -/
def projectiveExcisionTrace
    (z : H_dR_support (j := ambientP5L.homOfLE
      (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
        projectiveProjectionNeighbourhood))
      (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (hProjectiveOpen projectiveProjectionNeighbourhood)
      (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12) :
    H_dR sP hP 2 :=
  kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
    (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
      ((projectiveCurveSupportExcision 12).symm z))

/-- The actual incidence correspondence, expressed on the two projection charts.
Comparing this value with `curveTrace_dR` is the remaining residue-trace identity. -/
theorem correspondenceTrace_gammaSupported_eq_excisionTrace (alpha : H_dR sX hX 4) :
    correspondenceTrace QcrGysinClassClosing.gammaSupported alpha =
      projectiveExcisionTrace
        ((projectiveCurveSupportExcision 12)
          (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
            (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
              QcrGysinClassClosing.gammaSupported
              (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))) := by
  unfold projectiveExcisionTrace
  rw [LinearEquiv.symm_apply_apply]
  exact (QcrGysinBTHodge.correspondenceTrace_apply QcrGysinClassClosing.gammaSupported alpha).trans
    (kunnethPushforward_supportedCup_eq_projectiveTrace QcrGysinClassClosing.gammaSupported alpha)

end QcrGysinBTFinalGlue

end

end

section

/-!
# Split logarithmic residues for the universal trace comparison

The concrete excised supported cup is defined below. The coefficient calculation
and splitting-field descent for logarithmic wedge residues are proved separately.
Identifying the projective trace of that class with these coordinate residues is
still a geometric obligation; the universal unit-normalized equality is not proved.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX)

namespace QcrGysinBTClosing

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] projectiveCurveSupportExcision
attribute [local irreducible] projectiveDivisorRestrictionHom supportedDivisorGysin
attribute [local irreducible] H_dR_cup H_dR_support_cup_right kunnethPushforward
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] QcrHypersurfaceResidue.traceP5
attribute [local irreducible] projectiveExcisionTrace correspondenceTrace restrictedCurveTrace
attribute [local irreducible] QcrGysinClassClosing.gammaSupported

/-- The degree-twelve support group on the actual two projection charts. -/
abbrev ExcisionSupport :=
  H_dR_support (j := ambientP5L.homOfLE
    (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
      projectiveProjectionNeighbourhood))
    (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12

/-- Cup with the actual glued incidence class, followed by supported divisor Gysin
and excision. The variable is the entire fourth de Rham class. -/
def excisedSupportedCup (alpha : H_dR sX hX 4) : ExcisionSupport :=
  (projectiveCurveSupportExcision 12)
    (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
      (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
        QcrGysinClassClosing.gammaSupported
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))

section SplitResidues

open scoped BigOperators

variable {K F E N : Type} [CommRing K] [Field F] [Field E] [Field N]
variable [Algebra K F] [Algebra K E] [Algebra K N] [Algebra F E] [Algebra F N]
variable [IsScalarTower K F E] [IsScalarTower K F N]
variable [Algebra.IsSeparable F E]

/-- After split-point coordinate expansions have been identified, the ordered
normal logarithmic residues of a cup product sum to the absolute differential trace.
This coefficient calculation does not identify the geometric projective trace
with these coordinate expansions. -/
theorem split_dlogWedge_residue_eq_differentialTrace {ι : Type} [Fintype ι]
    (sigma : ι → E →ₐ[F] N)
    (htrace : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, sigma i x)
    (c p q : ℕ) (omega₁ : deRhamModule K E p) (omega₂ : deRhamModule K E q)
    (eta : ι → iteratedLaurentRing
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c)
    (hconst : ∀ i, iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c (eta i) =
        (deRhamMap ((sigma i).restrictScalars K) p omega₁).1) :
    (∑ i, iteratedLaurentResidue
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
      (iteratedDlogCoefficient
        (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c *
        (eta i * iteratedLaurentConst
          (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
          (deRhamMap ((sigma i).restrictScalars K) q omega₂).1))) =
      (deRhamMap (IsScalarTower.toAlgHom K F N) (p + q)
        (finiteDiffTrace K F E (p + q) (deRhamWedge K E p q omega₁ omega₂))).1 :=
  calc
    _ = ∑ i, (deRhamWedge K N p q
        (deRhamMap ((sigma i).restrictScalars K) p omega₁)
        (deRhamMap ((sigma i).restrictScalars K) q omega₂)).1 :=
      Finset.sum_congr rfl fun i _ ↦
        iteratedLaurent_dlog_deRhamWedge_residue c p q _ _ (eta i) (hconst i)
    _ = ∑ i, (deRhamMap ((sigma i).restrictScalars K) (p + q)
        (deRhamWedge K E p q omega₁ omega₂)).1 :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (fun omega : deRhamModule K N (p + q) ↦ omega.1)
          (deRhamMap_wedge ((sigma i).restrictScalars K) p q omega₁ omega₂).symm
    _ = _ := by
      simpa only [Submodule.coe_sum] using
        (congrArg (fun omega : deRhamModule K N (p + q) ↦ omega.1)
          (finiteDiffTrace_eq_sum_of_embeddings K F E N sigma htrace (p + q)
            (deRhamWedge K E p q omega₁ omega₂))).symm

/-- Injectivity on absolute differential forms descends the split logarithmic
residue calculation. The geometric calculation supplies `hsplit`. -/
theorem differentialTrace_wedge_eq_of_split_dlog_residues
    [Algebra.IsSeparable F N] {ι : Type} [Fintype ι]
    (sigma : ι → E →ₐ[F] N)
    (htrace : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, sigma i x)
    (c p q : ℕ) (omega₁ : deRhamModule K E p) (omega₂ : deRhamModule K E q)
    (eta : ι → iteratedLaurentRing
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c)
    (hconst : ∀ i, iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c (eta i) =
        (deRhamMap ((sigma i).restrictScalars K) p omega₁).1)
    (theta : deRhamModule K F (p + q))
    (hsplit : (deRhamMap (IsScalarTower.toAlgHom K F N) (p + q) theta).1 =
      ∑ i, iteratedLaurentResidue
        (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
        (iteratedDlogCoefficient
          (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c *
          (eta i * iteratedLaurentConst
            (RingCat.of (ExteriorAlgebra N (KaehlerDifferential K N))) c
            (deRhamMap ((sigma i).restrictScalars K) q omega₂).1))) :
    theta = finiteDiffTrace K F E (p + q) (deRhamWedge K E p q omega₁ omega₂) :=
  deRhamMap_injective_of_isSeparable K F N (p + q)
    (Subtype.ext (hsplit.trans
      (split_dlogWedge_residue_eq_differentialTrace sigma htrace c p q
        omega₁ omega₂ eta hconst)))

end SplitResidues

end QcrGysinBTClosing

end

end

section

/-!
# Projective residue comparison: support models and scalar normalization

This module supplies the concrete two-chart support model and the scalar
normalization argument for the `(2, 10)` Künneth contraction.

The geometric normal-residue functional has not yet been constructed here.
In particular, the scalar-functional lemmas below do not assert that a supported
residue calculation factors through the scalar top cohomology of projective space.
-/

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

end

end

section

/-!
# Five-variable Laurent coefficients and projective residue descent

The coefficient calculations below are unconditional. The geometric descent is
parameterized by `StdResidueLocalData`: constructing its expansion map on actual
Kähler forms, and proving its two boundary laws, remain separate obligations.
In particular this module does not identify `traceP5` with a Laurent coefficient
by definition.

An explicit normalized geometric cocycle and the comparison for arbitrary
product cocycles are not constructed here. The names ending in `Of` require
the stated local geometric data and do not assert its existence.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinalGlue QcrGysinBTClosing
open QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5 projStdCover)

namespace QcrGysinBTStdResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision
attribute [local irreducible] projectiveExcisionTrace

/-- Exponents in the ordered coordinates `u₁, …, u₅`. -/
abbrev LaurentExponent := Fin 5 → ℤ

/-- The exponent of the volume form's residue coefficient. -/
def residueExponent : LaurentExponent := fun _ ↦ -1

section Coefficients

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Finite Laurent coefficients of a volume form, with coefficients in `V`. -/
abbrev LaurentCoefficients (V : Type*) [Zero V] := LaurentExponent →₀ V

/-- Extract the coefficient of `u₁⁻¹ ⋯ u₅⁻¹`. -/
def laurentResidue : LaurentCoefficients V →ₗ[K] V :=
  Finsupp.lapply residueExponent

@[simp]
theorem laurentResidue_single (m : LaurentExponent) (v : V) :
    laurentResidue (K := K) (Finsupp.single m v) =
      if m = residueExponent then v else 0 := by
  classical
  simp [laurentResidue, Finsupp.single_apply]

/-- Differentiation of Laurent coefficients in one coordinate. -/
def laurentPartial (i : Fin 5) : LaurentCoefficients V →ₗ[K] LaurentCoefficients V :=
  Finsupp.lsum K fun m ↦
    (Finsupp.lsingle (m - Pi.single i 1)).comp ((m i : K) • LinearMap.id)

@[simp]
theorem laurentPartial_single (i : Fin 5) (m : LaurentExponent) (v : V) :
    laurentPartial (K := K) i (Finsupp.single m v) =
      Finsupp.single (m - Pi.single i 1) ((m i : K) • v) := by
  simp [laurentPartial]

/-- The residue coefficient of a Laurent partial derivative is zero. -/
theorem laurentResidue_partial (i : Fin 5) (f : LaurentCoefficients V) :
    laurentResidue (K := K) (laurentPartial (K := K) i f) = 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single m v =>
    rw [laurentPartial_single, laurentResidue_single]
    split_ifs with hm
    · have hi := congrFun hm i
      have hmi : m i = 0 := by
        simpa [residueExponent] using hi
      simp [hmi]
    · rfl

/-- Coefficient form of `d` on a Laurent 4-form, ordered by the missing coordinate. -/
def laurentFourFormDifferential (f : Fin 5 → LaurentCoefficients V) :
    LaurentCoefficients V :=
  ∑ i : Fin 5, (-1 : K) ^ i.val • laurentPartial (K := K) i (f i)

/-- Every exact Laurent volume form has zero residue. -/
theorem laurentResidue_fourFormDifferential (f : Fin 5 → LaurentCoefficients V) :
    laurentResidue (K := K) (laurentFourFormDifferential (K := K) f) = 0 := by
  simp [laurentFourFormDifferential, laurentResidue_partial]

/-- A coefficient expansion regular at `uᵢ = 0` has no residue term. -/
theorem laurentResidue_eq_zero_of_regular (i : Fin 5) (f : LaurentCoefficients V)
    (hf : ∀ m, m i < 0 → f m = 0) :
    laurentResidue (K := K) f = 0 :=
  hf residueExponent (by simp [residueExponent])

/-- Exponent after changing from the chart `X₁ ≠ 0` to `X₀ ≠ 0`,
including the factor `-u₁⁻⁶` in the Jacobian. -/
def chartZeroExponent (a : ℕ) (b : Fin 4 → ℤ) : LaurentExponent :=
  Fin.cons (-((a : ℤ) + ∑ i : Fin 4, b i + 6)) b

/-- The missing-`X₀` chart cannot produce the residue exponent. -/
theorem chartZeroExponent_ne (a : ℕ) (b : Fin 4 → ℤ) :
    chartZeroExponent a b ≠ residueExponent := by
  intro h
  have hb : ∀ i, b i = -1 := fun i ↦ congrFun h i.succ
  have hzero := congrFun h 0
  simp [chartZeroExponent, residueExponent, hb] at hzero
  omega

/-- The actual Jacobian sign is immaterial because the target exponent is absent. -/
theorem laurentResidue_chartZero_monomial (a : ℕ) (b : Fin 4 → ℤ) (v : V) :
    laurentResidue (K := K) (Finsupp.single (chartZeroExponent a b) (-v)) = 0 := by
  simp [chartZeroExponent_ne]

/-- Linear extension of the missing-`X₀` chart's monomial formula. -/
def chartZeroExpansion : ((ℕ × (Fin 4 → ℤ)) →₀ V) →ₗ[K] LaurentCoefficients V :=
  Finsupp.lsum K fun ab ↦
    (Finsupp.lsingle (chartZeroExponent ab.1 ab.2)).comp (-LinearMap.id)

/-- Every finite form expansion from the missing-`X₀` chart has zero residue. -/
theorem laurentResidue_chartZeroExpansion (f : (ℕ × (Fin 4 → ℤ)) →₀ V) :
    laurentResidue (K := K) (chartZeroExpansion (K := K) f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single ab v =>
    simpa [chartZeroExpansion] using
      laurentResidue_chartZero_monomial (K := K) ab.1 ab.2 v

end Coefficients

section AlternatingComponent

variable {K : Type*} [Field K] [CharZero K] {X : Scheme}
variable (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)

/-- Evaluation of one bidegree on one ordered intersection. -/
def altComponent (p q : ℕ) (alpha : Fin (q + 1) → Fin U.m) :
    (cechAltBicomplex sX U).totObj (p + q) →ₗ[K]
      deRhamSec sX (U.inter alpha) p where
  toFun w := (w p q ⟨rfl⟩).1 alpha
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Only the horizontal and vertical incoming components contribute to `(5,5)`. -/
theorem altComponent_diff_five (alpha : Fin 6 → Fin U.m)
    (w : (cechAltBicomplex sX U).totObj 9) :
    altComponent sX U 5 5 alpha ((cechAltBicomplex sX U).totD 9 w) =
      deRhamDiff K _ 4 ((w 4 5 ⟨rfl⟩).1 alpha) +
      (-1 : ℤ) ^ 5 • ∑ j : Fin 6, (-1 : ℤ) ^ j.val •
        deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5
          ((w 5 4 ⟨rfl⟩).1 (alpha ∘ j.succAbove)) := by
  rfl

/-- A functional on the last intersection kills total boundaries if it kills
exact forms and the restrictions from the six faces. -/
theorem altComponent_residue_boundary (alpha : Fin 6 → Fin U.m)
    (ell : deRhamSec sX (U.inter alpha) 5 →ₗ[K] K)
    (hH : ∀ eta : deRhamSec sX (U.inter alpha) 4,
      ell (deRhamDiff K _ 4 eta) = 0)
    (hV : ∀ (j : Fin 6)
      (eta : deRhamSec sX (U.inter (alpha ∘ j.succAbove)) 5),
      ell (deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5 eta) = 0)
    (w : (cechAltBicomplex sX U).totObj 9) :
    ell (altComponent sX U 5 5 alpha ((cechAltBicomplex sX U).totD 9 w)) = 0 := by
  rw [altComponent_diff_five]
  simp only [map_add, map_zsmul, map_sum, hH, hV, smul_zero,
    Finset.sum_const_zero, add_zero]

end AlternatingComponent

section FunctionalDescent

variable {K : Type*} [Field K]

/-- Descend a cochain functional that kills incoming boundaries to cohomology. -/
def cochainFunctionalH (C : KComplex K) (n : ℤ) (ell : C.obj n →ₗ[K] K)
    (hell : ∀ x, ell (C.dEq (sub_add_cancel n 1) x) = 0) : C.H n →ₗ[K] K :=
  (C.boundariesInCycles n).liftQ (ell.comp (C.cycles n).subtype) (by
    rintro z hz
    obtain ⟨eta, heta⟩ := hz
    change ell z.val = 0
    exact (congrArg ell heta).symm.trans (hell eta))

@[simp]
theorem cochainFunctionalH_mkH (C : KComplex K) (n : ℤ) (ell : C.obj n →ₗ[K] K)
    (hell : ∀ x, ell (C.dEq (sub_add_cancel n 1) x) = 0)
    (w : C.obj n) (hw : C.d n w = 0) :
    cochainFunctionalH C n ell hell (C.mkH n w hw) = ell w := rfl

end FunctionalDescent

section GeometricDescent

variable {K : Type*} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (hX : Nonempty (FinAffineCover X)) (U : FinAffineCover X)
variable (alpha : Fin 6 → Fin U.m)

/-- Alternating-cover comparison in degree ten. -/
def altCohomEquiv : (cechAltComplex sX U).H 10 ≃ₗ[K] H_dR sX hX 10 :=
  ((cechAltIncl_isQuasiIso sX U).equiv 10).trans (H_dR_equiv sX hX U 10)

/-- Canonical class of an alternating cocycle in degree ten. -/
def altClass (w : (cechAltComplex sX U).obj 10)
    (hw : (cechAltComplex sX U).d 10 w = 0) : H_dR sX hX 10 :=
  altCohomEquiv sX hX U ((cechAltComplex sX U).mkH 10 w hw)

/-- Local expansion and its geometric boundary obligations. No instance of this
structure on projective space is asserted in this module. -/
structure LocalResidueData where
  expand : deRhamSec sX (U.inter alpha) 5 →ₗ[K] LaurentCoefficients K
  exact_zero : ∀ eta : deRhamSec sX (U.inter alpha) 4,
    laurentResidue (K := K) (expand (deRhamDiff K _ 4 eta)) = 0
  face_zero : ∀ (j : Fin 6)
    (eta : deRhamSec sX (U.inter (alpha ∘ j.succAbove)) 5),
    laurentResidue (K := K)
      (expand (deRhamSecRes sX (opensInter_le_face U.open_ alpha j) 5 eta)) = 0

/-- Evaluate the local residue on the top component. -/
def localRawResidue (D : LocalResidueData sX U alpha) :
    (cechAltComplex sX U).obj 10 →ₗ[K] K :=
  (laurentResidue (K := K)).comp (D.expand.comp (altComponent sX U 5 5 alpha))

omit [X.IsSeparated] in
/-- Local exactness and the six face laws kill incoming total boundaries. -/
theorem localRawResidue_boundary (D : LocalResidueData sX U alpha)
    (eta : (cechAltComplex sX U).obj (10 - 1)) :
    localRawResidue sX U alpha D
      ((cechAltComplex sX U).dEq (sub_add_cancel (10 : ℤ) 1) eta) = 0 :=
  altComponent_residue_boundary sX U alpha
    ((laurentResidue (K := K)).comp D.expand) D.exact_zero D.face_zero eta

/-- Descended residue for supplied local geometric data. -/
def localResidue (D : LocalResidueData sX U alpha) : H_dR sX hX 10 →ₗ[K] K :=
  (cochainFunctionalH (cechAltComplex sX U) 10 (localRawResidue sX U alpha D)
    (localRawResidue_boundary sX U alpha D)).comp
      (altCohomEquiv sX hX U).symm.toLinearMap

/-- The descent retains the given Laurent coefficient on every cocycle. -/
theorem localResidue_eval_alt (D : LocalResidueData sX U alpha)
    (w : (cechAltComplex sX U).obj 10)
    (hw : (cechAltComplex sX U).d 10 w = 0) :
    localResidue sX hX U alpha D (altClass sX hX U w hw) =
      laurentResidue (K := K) (D.expand (altComponent sX U 5 5 alpha w)) :=
  congrArg (cochainFunctionalH (cechAltComplex sX U) 10 (localRawResidue sX U alpha D)
    (localRawResidue_boundary sX U alpha D))
      ((altCohomEquiv sX hX U).symm_apply_apply
        ((cechAltComplex sX U).mkH 10 w hw))

end GeometricDescent

attribute [local irreducible] cechAltBicomplex altComponent
attribute [local irreducible] localRawResidue localResidue altCohomEquiv altClass

/-- The actual six-open standard cover. -/
abbrev stdCover := projStdCover GenericField 5

/-- Alternating cochains on that cover, with total differential. -/
abbrev stdAltComplex := cechAltComplex sP5 stdCover

/-- The ordered six-fold intersection. -/
def stdFullIndex : Fin 6 → Fin stdCover.m := id

/-- Comparison of alternating cohomology on the standard cover with canonical cohomology. -/
def stdAltEquiv : stdAltComplex.H 10 ≃ₗ[GenericField] H_dR sP5 hP5 10 :=
  altCohomEquiv sP5 hP5 stdCover

/-- The canonical class of an actual alternating cocycle. -/
def stdAltClass (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    H_dR sP5 hP5 10 :=
  altClass sP5 hP5 stdCover w hw

/-- Project onto the volume form on the ordered six-fold intersection. -/
def stdTopComponent : stdAltComplex.obj 10 →ₗ[GenericField]
    deRhamSec sP5 (stdCover.inter stdFullIndex) 5 :=
  altComponent sP5 stdCover 5 5 stdFullIndex

/-- Geometric input for residue descent. The expansion map must be constructed on
actual Kähler forms; these fields are obligations, not supplied instances.
The horizontal law concerns exact 5-forms and the face law concerns all six
omitted-index intersections. -/
abbrev StdResidueLocalData := LocalResidueData sP5 stdCover stdFullIndex

/-- Cochain-level residue obtained from a specified geometric expansion. -/
def stdRawResidue (D : StdResidueLocalData) :
    stdAltComplex.obj 10 →ₗ[GenericField] GenericField :=
  localRawResidue sP5 stdCover stdFullIndex D

/-- The two local boundary laws suffice for the total differential. -/
theorem stdRawResidue_boundary (D : StdResidueLocalData)
    (eta : stdAltComplex.obj (10 - 1)) :
    stdRawResidue D (stdAltComplex.dEq (sub_add_cancel (10 : ℤ) 1) eta) = 0 :=
  localRawResidue_boundary sP5 stdCover stdFullIndex D eta

/-- The descended functional for a supplied geometric expansion. This definition
does not choose or assert the existence of such an expansion. -/
def projStdResidueOf (D : StdResidueLocalData) :
    H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  localResidue sP5 hP5 stdCover stdFullIndex D

/-- Evaluate the descended functional on any alternating standard-cover cocycle. -/
theorem projStdResidueOf_eval_alt (D : StdResidueLocalData)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    projStdResidueOf D (stdAltClass w hw) =
    laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) :=
  localResidue_eval_alt sP5 hP5 stdCover stdFullIndex D w hw

/-- A residue-one cocycle forces nonvanishing on the normalized flag class. -/
theorem projStdResidueOf_flag_ne_zero (D : StdResidueLocalData)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0)
    (hres : laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) = 1) :
    projStdResidueOf D (traceP5.symm 1) ≠ 0 := by
  intro hz
  have h := QcrGysinBTProjectiveResidue.scalarFunctional_eq_mul_traceP5
    (projStdResidueOf D) (stdAltClass w hw)
  rw [projStdResidueOf_eval_alt, hres, hz, zero_mul] at h
  exact one_ne_zero h

/-- The frozen excision comparison applies to any constructed local residue
with a residue-one alternating cocycle. -/
theorem exists_unit_projectiveExcisionTrace_eq_projStdResidueOf
    (D : StdResidueLocalData) (w : stdAltComplex.obj 10)
    (hw : stdAltComplex.d 10 w = 0)
    (hres : laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) = 1) :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
          (projStdResidueOf D)
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  QcrGysinBTProjectiveResidue.exists_unit_projectiveExcisionTrace_eq_scalarFunctional
    (projStdResidueOf D) (projStdResidueOf_flag_ne_zero D w hw hres)

/-- Transport the functional to the new coordinates along inverse pullback.
The pullback of a standard-coordinate class has its original residue. -/
def projChangedStdResidueOf (D : StdResidueLocalData) :
    H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  (projStdResidueOf D).comp projChangeTopEquiv.symm.toLinearMap

theorem projChangedStdResidueOf_pullback (D : StdResidueLocalData)
    (z : H_dR sP5 hP5 10) :
    projChangedStdResidueOf D (H_dR_pullback projChange_comp_sP5 hP5 hP5 10 z) =
      projStdResidueOf D z :=
  congrArg (projStdResidueOf D) (projChangeTopEquiv.symm_apply_apply z)

/-- Künneth evaluation for a pure tensor represented by an alternating cocycle
on the projective factor. This is not an arbitrary product-cochain formula. -/
theorem kunnethPushforward_projStdResidueOf_single_alt
    (D : StdResidueLocalData) (u : H_dR sP hP 2)
    (w : stdAltComplex.obj 10) (hw : stdAltComplex.d 10 w = 0) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10
      (projStdResidueOf D)
      (H_dR_kunnethMap projectiveProductData hP hP5 hAmbientP5L 12
        (HdRTensor.single sP hP sP5 hP5 2 10
          (u ⊗ₜ[GenericField] stdAltClass w hw))) =
      laurentResidue (K := GenericField) (D.expand (stdTopComponent w)) • u := by
  rw [kunnethPushforward_single_tmul, projStdResidueOf_eval_alt]

end QcrGysinBTStdResidue

end

end

section

/-!
# Coordinates for the standard projective residue

The Laurent variables are ordered by `X₁/X₀, …, X₅/X₀`. This module constructs
evaluation of actual sections, the Laurent Kähler basis, the ordered top-form
expansion, and its exact-form boundary law. It also constructs the residue-one
form in the Laurent ring.

The six face-restriction laws, the section-ring equivalence, and a normalized
projective Čech cocycle remain to be constructed. Consequently this module
does not yet supply `StdResidueLocalData` or an unconditional projective residue.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinBTStdResidue

namespace QcrGysinBTStdData

abbrev LaurentRing := AddMonoidAlgebra GenericField LaurentExponent

/-- A Laurent monomial, together with its explicit inverse. -/
def monomialUnit (m : LaurentExponent) : LaurentRingˣ where
  val := AddMonoidAlgebra.single m 1
  inv := AddMonoidAlgebra.single (-m) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl

/-- Homogeneous coordinates evaluated in the chart `X₀ = 1`. -/
def homogeneousCoordinate : Fin 6 → LaurentRingˣ :=
  Fin.cases 1 (fun i ↦ monomialUnit (Pi.single i 1))

/-- Dehomogenization with all five affine coordinates inverted. -/
def homogeneousEvaluation : MvPolynomial (Fin 6) GenericField →ₐ[GenericField] LaurentRing :=
  MvPolynomial.aeval (fun i ↦ (homogeneousCoordinate i : LaurentRing))

theorem homogeneousEvaluation_simplexProd_isUnit {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    IsUnit (homogeneousEvaluation (simplexProd GenericField 5 α)) := by
  simp only [simplexProd, map_prod, homogeneousEvaluation, MvPolynomial.aeval_X]
  exact isUnit_iff_exists_inv.mpr
    ⟨∏ i, ((homogeneousCoordinate (α i))⁻¹ : LaurentRingˣ), by
      rw [← Finset.prod_mul_distrib]
      simp⟩

/-- Evaluation on the ordinary localization at an intersection's simplex product. -/
def localizedEvaluation {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Localization.Away (simplexProd GenericField 5 α) →ₐ[GenericField] LaurentRing :=
  IsLocalization.Away.liftAlgHom (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α)

/-- Evaluation on the degree-zero homogeneous localization. -/
def homogeneousAwayEvaluation {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
      →ₐ[GenericField] LaurentRing where
  toRingHom := (localizedEvaluation α).toRingHom.comp
    (ProjSecAway.valHom (projZeroEquiv GenericField 5) _)
  commutes' c := by
    change localizedEvaluation α
      (ProjSecAway.valHom (projZeroEquiv GenericField 5) _ (algebraMap GenericField _ c)) = _
    have h : ProjSecAway.valHom (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
        (algebraMap GenericField _ c) =
        algebraMap (MvPolynomial (Fin 6) GenericField) _ (MvPolynomial.C c) :=
      Localization.mk_one_eq_algebraMap (MvPolynomial.C c)
    rw [h]
    change localizedEvaluation α (algebraMap _ _ (algebraMap GenericField _ c)) = _
    rw [← IsScalarTower.algebraMap_apply GenericField (MvPolynomial (Fin 6) GenericField),
      (localizedEvaluation α).commutes]

/-- The existing Proj section comparison on each standard-cover intersection. -/
def intersectionSectionEquiv {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 α)
      ≃ₐ[GenericField] Sec sP5 ((projStdCover GenericField 5).inter α) :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    (simplexProd_mem GenericField 5 α) (Nat.succ_pos q)).trans
      (secEquivOfEq sP5 (projStdCover_inter_eq_basicOpen GenericField 5 α).symm)

/-- Laurent evaluation of actual sections on an intersection of standard opens. -/
def intersectionToLaurent {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    Sec sP5 ((projStdCover GenericField 5).inter α) →ₐ[GenericField] LaurentRing :=
  (homogeneousAwayEvaluation α).comp (intersectionSectionEquiv α).symm.toAlgHom

/-- Laurent differentiation, transported from the frozen coefficient calculus. -/
def partialLinear (i : Fin 5) : LaurentRing →ₗ[GenericField] LaurentRing :=
  (AddMonoidAlgebra.coeffLinearEquiv GenericField).symm.toLinearMap.comp
    ((laurentPartial (K := GenericField) i).comp
      (AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap)

@[simp]
theorem partialLinear_single (i : Fin 5) (m : LaurentExponent) (c : GenericField) :
    partialLinear i (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (m - Pi.single i 1) ((m i : GenericField) * c) := by
  change AddMonoidAlgebra.ofCoeff
    (laurentPartial (K := GenericField) i (Finsupp.single m c)) = _
  rw [laurentPartial_single]
  rfl

/-- Each Laurent partial is an actual derivation of the Laurent ring. -/
def partialDerivation (i : Fin 5) : Derivation GenericField LaurentRing LaurentRing where
  toLinearMap := partialLinear i
  map_one_eq_zero' := by
    change partialLinear i (AddMonoidAlgebra.single 0 1) = 0
    simp
  leibniz' f g := by
    change partialLinear i (f * g) = f • partialLinear i g + g • partialLinear i f
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      induction g using AddMonoidAlgebra.induction_on with
      | of n =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd,
          AddMonoidAlgebra.single_mul_single, one_mul, smul_eq_mul,
          partialLinear_single, mul_one]
        have h₁ : m + (n - Pi.single i 1) = m + n - Pi.single i 1 := by abel
        have h₂ : n + (m - Pi.single i 1) = m + n - Pi.single i 1 := by abel
        rw [h₁, h₂, ← AddMonoidAlgebra.single_add]
        congr 1
        simp [add_comm]
      | add g₁ g₂ ih₁ ih₂ =>
        rw [mul_add, map_add, map_add, smul_add, add_smul, ih₁, ih₂]
        abel
      | smul r g ih =>
        rw [mul_smul_comm, map_smul, map_smul, ih]
        simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, smul_add, add_smul, ih₁, ih₂]
      abel
    | smul r f ih =>
      rw [smul_mul_assoc, map_smul, map_smul, ih]
      simp only [smul_add, smul_eq_mul, mul_smul_comm, smul_mul_assoc]

/-- The ordered dual volume element `∂/∂u₁ ∧ ⋯ ∧ ∂/∂u₅`. -/
def volumeCoefficient : deRhamModule GenericField LaurentRing 5 →ₗ[LaurentRing] LaurentRing :=
  exteriorPower.pairingDual LaurentRing (KaehlerDifferential GenericField LaurentRing) 5
    (exteriorPower.ιMulti LaurentRing 5 (fun i ↦ (partialDerivation i).liftKaehlerDifferential))

/-- Coefficients of an actual top Kähler form on the six-fold intersection. -/
def stdExpansion : deRhamSec sP5 (stdCover.inter stdFullIndex) 5
    →ₗ[GenericField] LaurentCoefficients GenericField :=
  (AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
    ((volumeCoefficient.restrictScalars GenericField).comp
      (deRhamMap (intersectionToLaurent stdFullIndex) 5))

/-- Logarithmic differentiation of Laurent monomials is additive in the exponent. -/
def monomialDlog : LaurentExponent →+ KaehlerDifferential GenericField LaurentRing where
  toFun m := (AddMonoidAlgebra.single (-m) 1 : LaurentRing) •
    KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1)
  map_zero' := by
    simp only [neg_zero, ← AddMonoidAlgebra.one_def, Derivation.map_one_eq_zero]
    exact smul_zero (A := KaehlerDifferential GenericField LaurentRing) (1 : LaurentRing)
  map_add' m n := by
    change (AddMonoidAlgebra.single (-(m + n)) 1 : LaurentRing) •
      KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single (m + n) 1) = _
    have h : (AddMonoidAlgebra.single (m + n) 1 : LaurentRing) =
        AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single n 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [h, Derivation.leibniz]
    rw [smul_add (AddMonoidAlgebra.single (-(m + n)) 1 : LaurentRing)
      ((AddMonoidAlgebra.single m 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single n 1))
      ((AddMonoidAlgebra.single n 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1))]
    simp only [smul_smul (M := LaurentRing)
      (α := KaehlerDifferential GenericField LaurentRing),
      AddMonoidAlgebra.single_mul_single, one_mul]
    have hm : -(m + n) + m = -n := by abel
    have hn : -(m + n) + n = -m := by abel
    rw [hm, hn, add_comm]

theorem monomialDlog_eq_sum (m : LaurentExponent) :
    monomialDlog m = ∑ i : Fin 5, m i • monomialDlog (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' m]
  simp only [map_sum, map_zsmul]

/-- The differentials in the prescribed order. -/
def coordinateDifferential (i : Fin 5) : KaehlerDifferential GenericField LaurentRing :=
  KaehlerDifferential.D GenericField LaurentRing
    (AddMonoidAlgebra.single (Pi.single i 1) 1)

theorem partial_coordinateDifferential (i j : Fin 5) :
    (partialDerivation i).liftKaehlerDifferential (coordinateDifferential j) =
      if i = j then 1 else 0 := by
  rw [coordinateDifferential, Derivation.liftKaehlerDifferential_comp_D]
  change partialLinear i (AddMonoidAlgebra.single (Pi.single j 1) 1) = _
  rw [partialLinear_single]
  by_cases h : i = j
  · subst j
    simp [← AddMonoidAlgebra.one_def]
  · simp [h]

theorem monomialDlog_mem_coordinate_span (m : LaurentExponent) :
    monomialDlog m ∈ Submodule.span LaurentRing (Set.range coordinateDifferential) := by
  rw [monomialDlog_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact (Submodule.span LaurentRing (Set.range coordinateDifferential)).toAddSubgroup.zsmul_mem
    (Submodule.smul_mem _ (AddMonoidAlgebra.single (-(Pi.single i 1)) 1 : LaurentRing)
      (Submodule.subset_span ⟨i, rfl⟩)) (m i)

theorem monomialDifferential_mem_coordinate_span (m : LaurentExponent) :
    KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) ∈
      Submodule.span LaurentRing (Set.range coordinateDifferential) := by
  have h : (AddMonoidAlgebra.single m 1 : LaurentRing) • monomialDlog m =
      KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) := by
    change (AddMonoidAlgebra.single m 1 : LaurentRing) •
      (AddMonoidAlgebra.single (-m) 1 : LaurentRing) •
        KaehlerDifferential.D GenericField LaurentRing (AddMonoidAlgebra.single m 1) = _
    rw [smul_smul (M := LaurentRing) (α := KaehlerDifferential GenericField LaurentRing),
      AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    exact one_smul LaurentRing _
  rw [← h]
  exact Submodule.smul_mem _ _ (monomialDlog_mem_coordinate_span m)

theorem coordinateDifferential_span :
    Submodule.span LaurentRing (Set.range coordinateDifferential) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation GenericField LaurentRing, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  induction f using AddMonoidAlgebra.induction_on with
  | of m => exact monomialDifferential_mem_coordinate_span m
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | smul r f hf =>
    rw [Derivation.map_smul]
    exact ((Submodule.span LaurentRing (Set.range coordinateDifferential)).restrictScalars
      GenericField).smul_mem r hf

/-- The ordered Laurent Kähler basis `du₁, …, du₅`. -/
def laurentDifferentialBasis :
    Module.Basis (Fin 5) LaurentRing (KaehlerDifferential GenericField LaurentRing) :=
  Module.Basis.mk
    (LinearIndependent.of_pairwise_dual_eq_zero_one coordinateDifferential
      (fun i ↦ (partialDerivation i).liftKaehlerDifferential)
      (fun i j h ↦ by simp only [partial_coordinateDifferential, h, reduceIte])
      (fun i ↦ by simp only [partial_coordinateDifferential, ↓reduceIte]))
    (by rw [coordinateDifferential_span])

@[simp]
theorem laurentDifferentialBasis_apply (i : Fin 5) :
    laurentDifferentialBasis i = coordinateDifferential i :=
  Module.Basis.mk_apply _ _ i

theorem laurentDifferentialBasis_coord (i : Fin 5) :
    laurentDifferentialBasis.coord i = (partialDerivation i).liftKaehlerDifferential := by
  apply laurentDifferentialBasis.ext
  intro j
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, laurentDifferentialBasis_apply,
    partial_coordinateDifferential]
  simp [Finsupp.single_apply, eq_comm]

theorem laurentDifferential_eq_sum (f : LaurentRing) :
    KaehlerDifferential.D GenericField LaurentRing f =
      ∑ i : Fin 5, partialLinear i f • coordinateDifferential i := by
  symm
  simpa only [← Module.Basis.coord_apply, laurentDifferentialBasis_coord,
    laurentDifferentialBasis_apply, Derivation.liftKaehlerDifferential_comp_D, partialDerivation,
    Derivation.mk_coe]
    using laurentDifferentialBasis.sum_repr (KaehlerDifferential.D GenericField LaurentRing f)

/-- The ordered Laurent volume form. -/
def laurentVolume : deRhamModule GenericField LaurentRing 5 :=
  exteriorPower.ιMulti LaurentRing 5 coordinateDifferential

theorem volumeCoefficient_laurentVolume : volumeCoefficient laurentVolume = 1 := by
  rw [volumeCoefficient, laurentVolume, exteriorPower.pairingDual_ιMulti_ιMulti]
  have h : Matrix.of (fun i j : Fin 5 ↦
      (partialDerivation j).liftKaehlerDifferential (coordinateDifferential i)) = 1 := by
    ext i j
    simp [partial_coordinateDifferential, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_one]

/-- The normalized residue form in Laurent coordinates. -/
def normalizedLaurentForm : deRhamModule GenericField LaurentRing 5 :=
  (AddMonoidAlgebra.single residueExponent 1 : LaurentRing) • laurentVolume

theorem normalizedLaurentForm_residue :
    laurentResidue (K := GenericField)
      (volumeCoefficient normalizedLaurentForm).coeff = 1 := by
  rw [normalizedLaurentForm, map_smul, volumeCoefficient_laurentVolume, smul_eq_mul, mul_one]
  simp

/-- Wedges of the ordered coordinate differentials, in any degree. -/
def coordinateWedge (p : ℕ) (v : Fin p → Fin 5) : deRhamModule GenericField LaurentRing p :=
  exteriorPower.ιMulti LaurentRing p (coordinateDifferential ∘ v)

theorem coordinateWedge_closed (p : ℕ) (v : Fin p → Fin 5) :
    deRhamTotalDiff GenericField LaurentRing (coordinateWedge p v).val = 0 := by
  change deRhamTotalDiff GenericField LaurentRing
    (ExteriorAlgebra.ιMulti LaurentRing p (coordinateDifferential ∘ v)) = 0
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    rw [show (1 : DeRhamAlg GenericField LaurentRing) = algebraMap LaurentRing _ 1 by simp,
      deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ p ih =>
    have h : ExteriorAlgebra.ιMulti LaurentRing (p + 1) (coordinateDifferential ∘ v) =
        ExteriorAlgebra.ι LaurentRing (coordinateDifferential (v 0)) *
          ExteriorAlgebra.ιMulti LaurentRing p (coordinateDifferential ∘ (fun i ↦ v i.succ)) := by
      simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail]
    rw [h, deRhamTotalDiff_mul, ih]
    change deRhamTotalDiff GenericField LaurentRing
      (ExteriorAlgebra.ι LaurentRing (KaehlerDifferential.D GenericField LaurentRing _)) * _ + _ * 0 = 0
    rw [deRhamTotalDiff_ι_D, zero_mul, mul_zero, add_zero]

theorem diff_smul_coordinateWedge_four (a : LaurentRing) (v : Fin 4 → Fin 5) :
    deRhamDiff GenericField LaurentRing 4 (a • coordinateWedge 4 v) =
      ∑ i : Fin 5, partialLinear i a • coordinateWedge 5 (Fin.cons i v) := by
  apply Subtype.ext
  change deRhamTotalDiff GenericField LaurentRing (a • (coordinateWedge 4 v).val) = _
  rw [Algebra.smul_def a (coordinateWedge 4 v).val,
    deRhamTotalDiff_mul, coordinateWedge_closed, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, laurentDifferential_eq_sum, map_sum, Finset.sum_mul,
    Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (partialLinear i a • ExteriorAlgebra.ι LaurentRing (coordinateDifferential i)) *
    (coordinateWedge 4 v).val = partialLinear i a • (coordinateWedge 5 (Fin.cons i v)).val
  rw [Algebra.smul_def (partialLinear i a) (ExteriorAlgebra.ι LaurentRing (coordinateDifferential i)),
    Algebra.smul_def (partialLinear i a) (coordinateWedge 5 (Fin.cons i v)).val, mul_assoc]
  rfl

/-- A coordinate wedge has a constant determinant coefficient. -/
def coordinateDeterminant (v : Fin 5 → Fin 5) : GenericField :=
  (Matrix.of fun i j : Fin 5 ↦ if j = v i then (1 : GenericField) else 0).det

theorem volumeCoefficient_coordinateWedge (v : Fin 5 → Fin 5) :
    volumeCoefficient (coordinateWedge 5 v) =
      algebraMap GenericField LaurentRing (coordinateDeterminant v) := by
  rw [volumeCoefficient, coordinateWedge, exteriorPower.pairingDual_ιMulti_ιMulti,
    coordinateDeterminant, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  by_cases h : j = v i <;> simp [partial_coordinateDifferential, Matrix.map_apply, h]
  rfl

theorem laurentResidue_partialLinear (i : Fin 5) (f : LaurentRing) :
    laurentResidue (K := GenericField) (partialLinear i f).coeff = 0 :=
  laurentResidue_partial i f.coeff

theorem laurentResidue_partialLinear_mul_constant (i : Fin 5) (f : LaurentRing)
    (c : GenericField) :
    laurentResidue (K := GenericField)
      (partialLinear i f * algebraMap GenericField LaurentRing c).coeff = 0 := by
  rw [mul_comm, ← Algebra.smul_def]
  change laurentResidue (K := GenericField) (c • (partialLinear i f).coeff) = 0
  rw [map_smul, laurentResidue_partialLinear, smul_zero]

/-- Coefficient residue of an actual Laurent Kähler volume form. -/
def laurentFormResidue : deRhamModule GenericField LaurentRing 5 →ₗ[GenericField] GenericField :=
  (laurentResidue (K := GenericField)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv GenericField).toLinearMap.comp
      (volumeCoefficient.restrictScalars GenericField))

theorem laurentFormResidue_diff_coordinateWedge (a : LaurentRing) (v : Fin 4 → Fin 5) :
    laurentFormResidue (deRhamDiff GenericField LaurentRing 4 (a • coordinateWedge 4 v)) = 0 := by
  rw [diff_smul_coordinateWedge_four, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change laurentResidue (K := GenericField)
    (volumeCoefficient (partialLinear i a • coordinateWedge 5 (Fin.cons i v))).coeff = 0
  rw [map_smul, volumeCoefficient_coordinateWedge, smul_eq_mul]
  exact laurentResidue_partialLinear_mul_constant i a _

theorem laurentFormResidue_diff (eta : deRhamModule GenericField LaurentRing 4) :
    laurentFormResidue (deRhamDiff GenericField LaurentRing 4 eta) = 0 := by
  rw [← (laurentDifferentialBasis.exteriorPower 4).sum_repr eta, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  have h : laurentDifferentialBasis.exteriorPower 4 s =
      coordinateWedge 4 (Set.powersetCard.ofFinEmbEquiv.symm s) := by
    rw [exteriorPower.basis_apply]
    simp [exteriorPower.ιMulti_family, coordinateWedge, Function.comp_def]
  rw [h]
  exact laurentFormResidue_diff_coordinateWedge _ _

/-- The actual geometric expansion kills exact top forms. -/
theorem stdExpansion_exact_zero
    (eta : deRhamSec sP5 (stdCover.inter stdFullIndex) 4) :
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamDiff GenericField _ 4 eta)) = 0 := by
  change laurentFormResidue
    (deRhamMap (intersectionToLaurent stdFullIndex) 5 (deRhamDiff GenericField _ 4 eta)) = 0
  rw [deRhamMap_diff]
  exact laurentFormResidue_diff _

end QcrGysinBTStdData

end

end

section

/-!
# The standard projective torus and its Laurent residue
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrHypersurfaceResidue QcrGysinBTStdResidue QcrGysinBTStdData

namespace QcrGysinBTStdSeal

universe w

private theorem clear_coefficients {K : Type*} [CommRing K]
    {A B C : Type w} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (φ : A →ₐ[K] C) (hcomp : g.comp f = φ)
    (p : ℕ) (ell : deRhamModule K C p →ₗ[C] C) (t a : A) (n : ℕ)
    (ω : deRhamModule K B p) (v : deRhamModule K A p)
    (hv : f t ^ n • ω = deRhamMap f p (a • v)) :
    φ t ^ n * ell (deRhamMap g p ω) = φ a * ell (deRhamMap φ p v) := by
  have h := congrArg (fun ξ ↦ ell (deRhamMap g p ξ)) hv
  rw [deRhamMap_smul, map_smul, map_pow] at h
  have ht : g (f t) = φ t := AlgHom.congr_fun hcomp t
  rw [ht] at h
  have hm := LinearMap.congr_fun (deRhamMap_comp g f p) (a • v)
  rw [hcomp] at hm
  change deRhamMap φ p (a • v) = deRhamMap g p (deRhamMap f p (a • v)) at hm
  rw [← hm, deRhamMap_smul, map_smul] at h
  simpa only [smul_eq_mul] using h

private def exponentInclusion : (Fin 5 →₀ ℕ) →+ LaurentExponent where
  toFun d i := d i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Inclusion of polynomial functions in the five-variable Laurent ring. -/
def polynomialToLaurent : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing where
  toRingHom := AddMonoidAlgebra.mapDomainRingHom GenericField exponentInclusion
  commutes' c := by
    change AddMonoidAlgebra.mapDomain exponentInclusion (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    rfl

theorem polynomialToLaurent_monomial (d : Fin 5 →₀ ℕ) (c : GenericField) :
    polynomialToLaurent (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun i ↦ (d i : ℤ)) c :=
  AddMonoidAlgebra.mapDomain_single

theorem polynomialToLaurent_injective : Function.Injective polynomialToLaurent := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  ext i
  exact Int.ofNat_inj.mp (congrFun h i)

private def allOnes : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

private def polynomialDenominator : MvPolynomial (Fin 5) GenericField :=
  MvPolynomial.monomial allOnes 1

private theorem polynomialToLaurent_denominator :
    polynomialToLaurent polynomialDenominator = AddMonoidAlgebra.single (fun _ ↦ 1) 1 :=
  polynomialToLaurent_monomial _ _

private theorem clear_monomial (m : LaurentExponent) :
    ∃ n a, polynomialToLaurent polynomialDenominator ^ n *
      AddMonoidAlgebra.single m (1 : GenericField) = polynomialToLaurent a := by
  let n := ∑ i : Fin 5, (m i).natAbs
  have hn (i : Fin 5) : 0 ≤ (n : ℤ) + m i := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) ↦
      Nat.zero_le (m k).natAbs) (Finset.mem_univ i)
    have h' : -(m i) ≤ ((m i).natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs] using neg_le_abs (m i)
    dsimp only [n]
    omega
  refine ⟨n, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i ↦ ((n : ℤ) + m i).toNat)) 1, ?_⟩
  rw [polynomialToLaurent_denominator, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, polynomialToLaurent_monomial, one_pow, one_mul]
  congr 1
  ext i
  simp [Int.toNat_of_nonneg (hn i)]

private theorem polynomialToLaurent_isAlgLocAway :
    IsAlgLocAway polynomialToLaurent polynomialDenominator := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polynomialToLaurent_denominator]
    exact (monomialUnit (fun _ ↦ 1)).isUnit
  · intro f
    induction f using AddMonoidAlgebra.induction_on with
    | of m => exact clear_monomial m
    | add f g hf hg =>
      obtain ⟨n, a, ha⟩ := hf
      obtain ⟨k, b, hb⟩ := hg
      refine ⟨n + k, polynomialDenominator ^ k * a + polynomialDenominator ^ n * b, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, mul_add]
      calc
        _ = polynomialToLaurent polynomialDenominator ^ k *
              (polynomialToLaurent polynomialDenominator ^ n * f) +
            polynomialToLaurent polynomialDenominator ^ n *
              (polynomialToLaurent polynomialDenominator ^ k * g) := by ring
        _ = _ := by rw [ha, hb]
    | smul c f hf =>
      obtain ⟨n, a, ha⟩ := hf
      exact ⟨n, c • a, by rw [mul_smul_comm, ha, map_smul]⟩
  · intro a b h
    exact ⟨0, by simpa using polynomialToLaurent_injective h⟩

private theorem isAlgLocAway_chart_mul {q : ℕ}
    {f a x : MvPolynomial (Fin 6) GenericField}
    (hf : f ∈ ProjGrad GenericField 5 1) (ha : a ∈ ProjGrad GenericField 5 (q • 1))
    (hx : x = f * a) :
    IsAlgLocAway (projAwayMapAlg (projZeroEquiv GenericField 5) ha hx)
      (ProjSecAway.mk (projZeroEquiv GenericField 5) hf q a ha) := by
  subst x
  exact isAlgLocAway_projAway_mul (projZeroEquiv GenericField 5) hf ha

private theorem tail_mem {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    simplexTailProd GenericField 5 α ∈ ProjGrad GenericField 5 (q • 1) := by
  simpa using simplexTailProd_mem GenericField 5 α

/-- The affine chart at the first vertex maps to its standard-cover intersection. -/
def chartToIntersection {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    MvPolynomial (Fin 5) GenericField →ₐ[GenericField] Sec sP5 (stdCover.inter α) :=
  (intersectionSectionEquiv α).toAlgHom.comp
    ((projAwayMapAlg (projZeroEquiv GenericField 5) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α)).comp
      (projAwayEquivPoly GenericField 5 (α 0)).symm.toAlgHom)

theorem chartToIntersection_isAlgLocAway {q : ℕ} (α : Fin (q + 1) → Fin 6) :
    IsAlgLocAway (chartToIntersection α)
      (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) := by
  have h := isAlgLocAway_of_equiv (f₂ := chartToIntersection α)
    (projAwayEquivPoly GenericField 5 (α 0))
    (intersectionSectionEquiv α) (fun a ↦ by simp [chartToIntersection])
    (isAlgLocAway_chart_mul (mem_ProjGrad_X GenericField 5 (α 0)) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α))
  simpa only [projAwayEquivPoly_mk] using h

theorem intersectionToLaurent_chart_X {q : ℕ} (α : Fin (q + 1) → Fin 6) (k : Fin 5) :
    intersectionToLaurent α (chartToIntersection α (MvPolynomial.X k)) =
      ((homogeneousCoordinate ((α 0).succAbove k) * (homogeneousCoordinate (α 0))⁻¹ :
        LaurentRingˣ) : LaurentRing) := by
  have hX : (projAwayEquivPoly GenericField 5 (α 0)).symm (MvPolynomial.X k) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 (α 0)) 1
        (MvPolynomial.X ((α 0).succAbove k))
        (by simpa using mem_ProjGrad_X GenericField 5 ((α 0).succAbove k)) := by
    apply (projAwayEquivPoly GenericField 5 (α 0)).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk, dehomogPoly_X_succAbove]
  simp only [chartToIntersection, intersectionToLaurent, AlgHom.comp_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.coe_toAlgHom, hX]
  change localizedEvaluation α (HomogeneousLocalization.val
    (projAwayMapAlg (projZeroEquiv GenericField 5) (tail_mem α)
      (simplexProd_eq_head_mul_tail GenericField 5 α) _)) = _
  rw [val_projAwayMapAlg]
  change IsLocalization.Away.lift (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α) _ = _
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pow_one]
  rw [simplexProd_eq_head_mul_tail, map_mul, map_mul]
  simp only [homogeneousEvaluation, MvPolynomial.aeval_X, Units.val_mul]
  have h := (homogeneousCoordinate (α 0)).val_inv
  linear_combination
    -(homogeneousCoordinate ((α 0).succAbove k) : LaurentRing) *
      (MvPolynomial.aeval (fun i ↦ (homogeneousCoordinate i : LaurentRing))
        (simplexTailProd GenericField 5 α)) * h

@[simp]
theorem polynomialToLaurent_X (i : Fin 5) :
    polynomialToLaurent (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  rw [MvPolynomial.X, polynomialToLaurent_monomial]
  congr 1
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem intersectionToLaurent_chart_zero {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (hα : α 0 = 0) :
    (intersectionToLaurent α).comp (chartToIntersection α) = polynomialToLaurent := by
  apply MvPolynomial.algHom_ext
  intro k
  simpa [hα, homogeneousCoordinate, monomialUnit] using intersectionToLaurent_chart_X α k

private theorem polynomialDenominator_eq_prod :
    polynomialDenominator = ∏ i : Fin 5, MvPolynomial.X i := by
  rw [polynomialDenominator, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [allOnes]

private theorem full_chart_denominator :
    dehomogPoly GenericField 5 (stdFullIndex 0)
      (simplexTailProd GenericField 5 stdFullIndex) = polynomialDenominator := by
  rw [polynomialDenominator_eq_prod]
  change dehomogPoly GenericField 5 0 (∏ i : Fin 5, MvPolynomial.X i.succ) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact dehomogPoly_X_succAbove GenericField 5 0 i

private theorem bijective_of_localizations
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra GenericField A] [Algebra GenericField B] [Algebra GenericField C]
    (f : A →ₐ[GenericField] B) (p : A →ₐ[GenericField] C)
    (g : B →ₐ[GenericField] C) (t : A)
    (hf : IsAlgLocAway f t) (hp : IsAlgLocAway p t)
    (hinj : Function.Injective p) (hcomm : ∀ a, g (f a) = p a) :
    Function.Bijective g := by
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    obtain ⟨n, a, ha⟩ := hf.surj b
    have hpa : p a = 0 := by
      rw [← hcomm, ← ha, map_mul, hb, mul_zero]
    have ha0 : a = 0 := hinj (hpa.trans (map_zero p).symm)
    apply (hf.map_unit.pow n).mul_left_cancel
    rw [ha, ha0, map_zero, mul_zero]
  · intro c
    obtain ⟨n, a, ha⟩ := hp.surj c
    obtain ⟨u, hu⟩ := hf.map_unit
    refine ⟨(↑u⁻¹ : B) ^ n * f a, ?_⟩
    apply (hp.map_unit.pow n).mul_left_cancel
    calc
      p t ^ n * g ((↑u⁻¹ : B) ^ n * f a) =
          g ((u : B) ^ n * ((↑u⁻¹ : B) ^ n * f a)) := by
            simp only [map_mul, map_pow, hu, hcomm]
      _ = g (f a) := by simp [← mul_assoc, ← mul_pow]
      _ = p a := hcomm a
      _ = p t ^ n * c := ha.symm

/-- The six-fold intersection has exactly the frozen Laurent section ring. -/
def stdFullSectionEquiv : Sec sP5 (stdCover.inter stdFullIndex)
    ≃ₐ[GenericField] LaurentRing :=
  AlgEquiv.ofBijective (intersectionToLaurent stdFullIndex)
    (bijective_of_localizations (chartToIntersection stdFullIndex) polynomialToLaurent
      (intersectionToLaurent stdFullIndex) polynomialDenominator
      (full_chart_denominator ▸ chartToIntersection_isAlgLocAway stdFullIndex)
      polynomialToLaurent_isAlgLocAway polynomialToLaurent_injective
      (AlgHom.congr_fun (intersectionToLaurent_chart_zero stdFullIndex rfl)))

@[simp]
theorem stdFullSectionEquiv_toAlgHom :
    stdFullSectionEquiv.toAlgHom = intersectionToLaurent stdFullIndex := rfl

private def stdFullSectionInverse : LaurentRing →ₐ[GenericField] Sec sP5 (stdCover.inter stdFullIndex) :=
  stdFullSectionEquiv.symm.toAlgHom

private theorem stdFullSection_comp_inverse :
    (intersectionToLaurent stdFullIndex).comp stdFullSectionInverse = AlgHom.id GenericField LaurentRing :=
  stdFullSectionEquiv.comp_symm

section NormalizedCocycle

attribute [local irreducible] Sec.commRing Sec.algebra

/-- The actual top form corresponding to the residue-one Laurent form. -/
def normalizedStdForm : deRhamSec sP5 (stdCover.inter stdFullIndex) 5 :=
  deRhamMap stdFullSectionInverse 5 normalizedLaurentForm

theorem normalizedStdForm_residue :
    laurentResidue (K := GenericField) (stdExpansion normalizedStdForm) = 1 := by
  change laurentFormResidue (deRhamMap (intersectionToLaurent stdFullIndex) 5
    (deRhamMap stdFullSectionInverse 5 normalizedLaurentForm)) = 1
  have h := LinearMap.congr_fun
    (deRhamMap_comp (intersectionToLaurent stdFullIndex) stdFullSectionInverse 5)
    normalizedLaurentForm
  rw [stdFullSection_comp_inverse, deRhamMap_id] at h
  exact (congrArg laurentFormResidue h.symm).trans normalizedLaurentForm_residue

theorem normalizedStdForm_closed :
    deRhamDiff GenericField _ 5 normalizedStdForm = 0 := by
  have : Subsingleton (deRhamModule GenericField LaurentRing 6) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt coordinateDifferential
      coordinateDifferential_span 6 (by simp)
  exact (deRhamMap_diff stdFullSectionInverse 5 normalizedLaurentForm).symm.trans
    ((congrArg (deRhamMap stdFullSectionInverse 6)
      (Subsingleton.elim (deRhamDiff GenericField LaurentRing 5 normalizedLaurentForm) 0)).trans
      (map_zero _))

section AlternatingTop

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (α₀ : Fin 6 → Fin m)
variable (ω : deRhamSec sX (opensInter V α₀) 5)

private def orderedTopCochain : cechObj sX V 5 5 :=
  fun α ↦ if h : α = α₀ then
    h.symm ▸ ((Nat.factorial 6 : K) • ω) else 0

private def alternatingTop : cechAltSubmodule sX V 5 5 :=
  ⟨cechAltProj sX V 5 5 (orderedTopCochain sX V α₀ ω),
    cechAltProj_isAlt sX V 5 5 (orderedTopCochain sX V α₀ ω)⟩

omit [CharZero K] in
private theorem orderedTopCochain_self :
    orderedTopCochain sX V α₀ ω α₀ = (Nat.factorial 6 : K) • ω :=
  dite_eq_left rfl

private theorem alternatingTop_eval (hinj : Function.Injective α₀) : (alternatingTop sX V α₀ ω).val α₀ = ω := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α₀ σ).symm) 5
        (orderedTopCochain sX V α₀ ω (α₀ ∘ σ))) = ω
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 6))]
  · simp only [map_one, Units.val_one, one_zsmul]
    have h := deRhamSecRes_cech_congr sX V (orderedTopCochain sX V α₀ ω)
      (show α₀ ∘ (1 : Equiv.Perm (Fin 6)) = α₀ from rfl)
      (le_of_eq (opensInter_comp_perm V α₀ 1).symm) (le_refl _)
    rw [h, deRhamSecRes_id, LinearMap.id_apply, orderedTopCochain_self,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 6)), one_smul]
  · intro σ _ hσ
    have hne : α₀ ∘ σ ≠ α₀ := by
      intro h
      apply hσ
      exact Equiv.ext (fun i ↦ hinj (congrFun h i))
    simp only [orderedTopCochain, dite_eq_right hne, map_zero, smul_zero]
  · simp

omit [CharZero K] in
private theorem orderedTopCochain_closed
    (hω : deRhamDiff K _ 5 ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ 5 (orderedTopCochain sX V α₀ ω α) = 0 := by
  unfold orderedTopCochain
  split_ifs with h
  · subst α
    exact (map_smul (deRhamDiff K _ 5) _ ω).trans (by rw [hω, smul_zero])
  · exact map_zero _

private theorem alternatingTop_closed (hω : deRhamDiff K _ 5 ω = 0) (α : Fin 6 → Fin m) :
    deRhamDiff K _ 5 ((alternatingTop sX V α₀ ω).val α) = 0 := by
  change deRhamDiff K _ 5
    (cechAltProj sX V 5 5 (orderedTopCochain sX V α₀ ω) α) = 0
  rw [cechAltProj_comm_deRhamDiff]
  have hz : (fun γ ↦ deRhamDiff K _ 5 (orderedTopCochain sX V α₀ ω γ)) =
      (0 : cechObj sX V 6 5) := funext (orderedTopCochain_closed sX V α₀ ω hω)
  rw [hz]
  exact congrFun (map_zero (cechAltProj sX V 6 5)) α

private def alternatingTotal (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) : (cechAltComplex sX U).obj 10 :=
  (cechAltBicomplex sX U).totSingle rfl (alternatingTop sX U.open_ α η)

private theorem alternatingTotal_closed (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) (hη : deRhamDiff K _ 5 η = 0) (hU : U.m ≤ 6) :
    (cechAltComplex sX U).d 10 (alternatingTotal sX U α η) = 0 := by
  apply (cechAltBicomplex sX U).totSingle_closed rfl (alternatingTop sX U.open_ α η)
  · exact Subtype.ext (funext (alternatingTop_closed sX U.open_ α η hη))
  · exact (cechAltSubmodule_subsingleton_of_ge sX U.open_ 5 6 hU).elim _ _

private theorem alternatingTotal_eval (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (η : deRhamSec sX (U.inter α) 5) (hα : Function.Injective α) :
    altComponent sX U 5 5 α (alternatingTotal sX U α η) = η :=
  alternatingTop_eval sX U.open_ α η hα

end AlternatingTop

/-- Antisymmetrize the ordered residue-one volume form. -/
def normalizedAltTop : cechAltSubmodule sP5 stdCover.open_ 5 5 :=
  alternatingTop sP5 stdCover.open_ stdFullIndex normalizedStdForm

/-- The normalized alternating total cocycle, concentrated in bidegree `(5,5)`. -/
def normalizedStdCocycle : stdAltComplex.obj 10 :=
  alternatingTotal sP5 stdCover stdFullIndex normalizedStdForm

theorem normalizedStdCocycle_closed : stdAltComplex.d 10 normalizedStdCocycle = 0 :=
  alternatingTotal_closed sP5 stdCover stdFullIndex normalizedStdForm normalizedStdForm_closed le_rfl

theorem normalizedStdCocycle_residue :
    laurentResidue (K := GenericField)
      (stdExpansion (stdTopComponent normalizedStdCocycle)) = 1 :=
  (congrArg (fun η ↦ laurentResidue (K := GenericField) (stdExpansion η))
    (alternatingTotal_eval sP5 stdCover stdFullIndex normalizedStdForm (fun _ _ h ↦ h))).trans
      normalizedStdForm_residue

end NormalizedCocycle

@[simp]
private theorem localizedEvaluation_algebraMap {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (a : MvPolynomial (Fin 6) GenericField) :
    localizedEvaluation α (algebraMap _ _ a) = homogeneousEvaluation a :=
  IsLocalization.Away.lift_eq (simplexProd GenericField 5 α)
    (homogeneousEvaluation_simplexProd_isUnit α) a

private theorem localizedEvaluation_fraction {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (n : ℕ) (a : MvPolynomial (Fin 6) GenericField) :
    localizedEvaluation α
      (Localization.mk a ⟨simplexProd GenericField 5 α ^ n, ⟨n, rfl⟩⟩) *
      homogeneousEvaluation (simplexProd GenericField 5 α) ^ n = homogeneousEvaluation a := by
  have h : (Localization.mk a ⟨simplexProd GenericField 5 α ^ n, ⟨n, rfl⟩⟩ :
      Localization.Away (simplexProd GenericField 5 α)) *
      algebraMap _ _ (simplexProd GenericField 5 α ^ n) = algebraMap _ _ a := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h' := congrArg (localizedEvaluation α) h
  rw [map_mul, localizedEvaluation_algebraMap α _, localizedEvaluation_algebraMap α _,
    map_pow] at h'
  exact h'

private theorem homogeneousAwayEvaluation_awayMap {q r d : ℕ}
    (α : Fin (q + 1) → Fin 6) (β : Fin (r + 1) → Fin 6)
    {g : MvPolynomial (Fin 6) GenericField} (hg : g ∈ ProjGrad GenericField 5 d)
    (hx : simplexProd GenericField 5 α = simplexProd GenericField 5 β * g)
    (z : ProjSecAway (projZeroEquiv GenericField 5) (simplexProd GenericField 5 β)) :
    homogeneousAwayEvaluation α (projAwayMapAlg (projZeroEquiv GenericField 5) hg hx z) =
      homogeneousAwayEvaluation β z := by
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (ProjGrad GenericField 5)
    (simplexProd_mem GenericField 5 β)
  apply ((homogeneousEvaluation_simplexProd_isUnit α).pow n).mul_right_cancel
  change localizedEvaluation α (HomogeneousLocalization.val
    (projAwayMapAlg (projZeroEquiv GenericField 5) hg hx
      (ProjSecAway.mk (projZeroEquiv GenericField 5) (simplexProd_mem GenericField 5 β)
        n a ha))) * _ = _
  rw [val_projAwayMapAlg, localizedEvaluation_fraction]
  change homogeneousEvaluation (a * g ^ n) =
    localizedEvaluation β (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5)
      (simplexProd_mem GenericField 5 β) n a ha).val *
        homogeneousEvaluation (simplexProd GenericField 5 α) ^ n
  rw [HomogeneousLocalization.Away.val_mk, hx, map_mul, map_mul, map_pow, mul_pow,
    ← mul_assoc, localizedEvaluation_fraction]

private theorem secEquivOfEq_secRes
    {Y : Scheme} (sY : Y ⟶ Spec (CommRingCat.of GenericField))
    {U₁ U₂ U₃ U₄ : Y.Opens} (h12 : U₂ ≤ U₁) (h24 : U₂ = U₄) (h13 : U₁ = U₃)
    (h34 : U₄ ≤ U₃) (x : Sec sY U₁) :
    secEquivOfEq sY h24 (secRes sY h12 x) = secRes sY h34 (secEquivOfEq sY h13 x) := by
  change (Y.presheaf.map (homOfLE h12).op ≫
    Y.presheaf.map (eqToIso h24.symm).op.hom).hom x =
      (Y.presheaf.map (eqToIso h13.symm).op.hom ≫
        Y.presheaf.map (homOfLE h34).op).hom x
  have h : Y.presheaf.map (homOfLE h12).op ≫
      Y.presheaf.map (eqToIso h24.symm).op.hom =
      Y.presheaf.map (eqToIso h13.symm).op.hom ≫
        Y.presheaf.map (homOfLE h34).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Y.presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun φ ↦ φ.hom x) h

/-- Laurent evaluation commutes with restriction from every omitted-chart face. -/
theorem intersectionToLaurent_face (j : Fin 6)
    (x : Sec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove))) :
    intersectionToLaurent stdFullIndex
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) x) =
        intersectionToLaurent (stdFullIndex ∘ j.succAbove) x := by
  let β := stdFullIndex ∘ j.succAbove
  have hx : simplexProd GenericField 5 stdFullIndex =
      simplexProd GenericField 5 β * MvPolynomial.X j :=
    (simplexProd_face_dvd GenericField 5 stdFullIndex j).trans (mul_comm _ _)
  have hle : projOpenH GenericField 5 (simplexProd GenericField 5 stdFullIndex) ≤
      projOpenH GenericField 5 (simplexProd GenericField 5 β) := by
    exact (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm.le.trans
      ((opensInter_le_face stdCover.open_ stdFullIndex j).trans
        (projStdCover_inter_eq_basicOpen GenericField 5 β).le)
  obtain ⟨z, rfl⟩ := (intersectionSectionEquiv β).surjective x
  have hres := projBasicOpenSecEquiv_res (projZeroEquiv GenericField 5)
    (simplexProd_mem GenericField 5 β) (Nat.succ_pos 4)
    (mem_ProjGrad_X GenericField 5 j) hx hle z
  have hc := secEquivOfEq_secRes sP5 hle
    (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm
    (projStdCover_inter_eq_basicOpen GenericField 5 β).symm
    (opensInter_le_face stdCover.open_ stdFullIndex j)
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      (simplexProd_mem GenericField 5 β) (Nat.succ_pos 4) z)
  have heq : secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)
      (intersectionSectionEquiv β z) = intersectionSectionEquiv stdFullIndex
        (projAwayMapAlg (projZeroEquiv GenericField 5) (mem_ProjGrad_X GenericField 5 j) hx z) :=
    hc.symm.trans (congrArg
      (secEquivOfEq sP5 (projStdCover_inter_eq_basicOpen GenericField 5 stdFullIndex).symm) hres)
  change homogeneousAwayEvaluation stdFullIndex
      ((intersectionSectionEquiv stdFullIndex).symm
        (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)
          (intersectionSectionEquiv β z))) =
    homogeneousAwayEvaluation β ((intersectionSectionEquiv β).symm (intersectionSectionEquiv β z))
  rw [heq, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  exact homogeneousAwayEvaluation_awayMap stdFullIndex β (mem_ProjGrad_X GenericField 5 j) hx z

attribute [local irreducible] Sec.commRing Sec.algebra

private theorem basis_singleton_span {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype I]
    (b : Module.Basis I R M) (i₀ : I) (hi : ∀ i, i = i₀) (v : M) :
    ∃ a : R, v = a • b i₀ := by
  classical
  refine ⟨b.repr v i₀, ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [Finset.sum_eq_single i₀]
  · intro i _ h
    exact (h (hi i)).elim
  · simp

private def topIndex : Set.powersetCard (Fin 5) 5 :=
  Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin 5)).toOrderEmbedding

private theorem topIndex_unique (s : Set.powersetCard (Fin 5) 5) : s = topIndex := by
  apply Subtype.ext
  have hs : s.val = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  have ht : topIndex.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp)
  exact hs.trans ht.symm

/-- Ordered polynomial volume form on any affine chart. -/
def polynomialVolume : deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) 5 :=
  exteriorPower.ιMulti (MvPolynomial (Fin 5) GenericField) 5
    (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))

private theorem polynomialVolume_basis :
    (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).exteriorPower 5 topIndex =
      polynomialVolume := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, topIndex,
    Equiv.symm_apply_apply]
  rfl

theorem exists_polynomialVolume_smul
    (η : deRhamModule GenericField (MvPolynomial (Fin 5) GenericField) 5) :
    ∃ a : MvPolynomial (Fin 5) GenericField, η = a • polynomialVolume := by
  obtain ⟨a, ha⟩ := basis_singleton_span
    ((KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5)).exteriorPower 5)
    topIndex topIndex_unique η
  exact ⟨a, ha.trans (congrArg (fun v ↦ a • v) polynomialVolume_basis)⟩

theorem polynomialToLaurent_volume :
    deRhamMap polynomialToLaurent 5 polynomialVolume = laurentVolume := by
  apply Subtype.ext
  change deRhamAlgMap polynomialToLaurent
    (ExteriorAlgebra.ιMulti _ 5 (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))) =
      ExteriorAlgebra.ιMulti _ 5 coordinateDifferential
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply, KaehlerDifferential.mvPolynomialBasis_apply, deRhamAlgMap_ι, kaehlerMap_D,
    polynomialToLaurent_X]
  rfl

theorem polynomialToLaurent_regular (a : MvPolynomial (Fin 5) GenericField) (i : Fin 5)
    (m : LaurentExponent) (hm : m i < 0) : (polynomialToLaurent a).coeff m = 0 := by
  change (Finsupp.mapDomain (fun d : Fin 5 →₀ ℕ ↦ fun i ↦ (d i : ℤ)) a.coeff) m = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨d, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg (d i))) hm

private def homogeneousExponent : Fin 6 → LaurentExponent :=
  Fin.cases 0 (fun i ↦ Pi.single i 1)

private theorem homogeneousCoordinate_val (j : Fin 6) :
    (homogeneousCoordinate j : LaurentRing) = AddMonoidAlgebra.single (homogeneousExponent j) 1 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem product_monomials {ι : Type*} (s : Finset ι) (e : ι → LaurentExponent) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (e i) 1 : LaurentRing)) =
      AddMonoidAlgebra.single (∑ i ∈ s, e i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      AddMonoidAlgebra.single_mul_single, one_mul]

private theorem polynomialToLaurent_dehomog :
    polynomialToLaurent.comp (dehomogPoly GenericField 5 0) = homogeneousEvaluation := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j using Fin.cases with
  | zero => simp [dehomogPoly_X_self, homogeneousEvaluation, homogeneousCoordinate]
  | succ i =>
    change polynomialToLaurent (dehomogPoly GenericField 5 0 (MvPolynomial.X i.succ)) = _
    have h := dehomogPoly_X_succAbove GenericField 5 0 i
    simp only [Fin.succAbove_zero] at h
    rw [h]
    rw [homogeneousEvaluation, MvPolynomial.aeval_X]
    change polynomialToLaurent (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1
    exact polynomialToLaurent_X i

private def chartDenominatorExponent {q : ℕ} (α : Fin (q + 1) → Fin 6) : LaurentExponent :=
  ∑ r : Fin q, homogeneousExponent (α r.succ)

private theorem chartDenominator_eval {q : ℕ} (α : Fin (q + 1) → Fin 6) (hα : α 0 = 0) :
    polynomialToLaurent (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) =
      AddMonoidAlgebra.single (chartDenominatorExponent α) 1 := by
  rw [hα, ← AlgHom.comp_apply, polynomialToLaurent_dehomog]
  change homogeneousEvaluation (∏ r : Fin q, MvPolynomial.X (α r.succ)) = _
  simp only [map_prod, homogeneousEvaluation, MvPolynomial.aeval_X, homogeneousCoordinate_val]
  exact product_monomials Finset.univ _

private theorem clear_chart_form {q : ℕ} (α : Fin (q + 1) → Fin 6) (hα : α 0 = 0)
    (ω : deRhamSec sP5 (stdCover.inter α) 5) :
    ∃ (n : ℕ) (a : MvPolynomial (Fin 5) GenericField),
      (AddMonoidAlgebra.single (chartDenominatorExponent α) 1 : LaurentRing) ^ n *
        volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω) = polynomialToLaurent a := by
  obtain ⟨n, η, hη⟩ := (chartToIntersection_isAlgLocAway α).deRham_surj 5 ω
  obtain ⟨a, rfl⟩ := exists_polynomialVolume_smul η
  refine ⟨n, a, ?_⟩
  have h := clear_coefficients (chartToIntersection α) (intersectionToLaurent α)
    polynomialToLaurent (intersectionToLaurent_chart_zero α hα) 5 volumeCoefficient
    (dehomogPoly GenericField 5 (α 0) (simplexTailProd GenericField 5 α)) a n ω polynomialVolume hη
  rw [chartDenominator_eval α hα, polynomialToLaurent_volume,
    volumeCoefficient_laurentVolume, mul_one] at h
  exact h

private theorem chart_zero_form_regular {q : ℕ} (α : Fin (q + 1) → Fin 6)
    (hα : α 0 = 0) (ω : deRhamSec sP5 (stdCover.inter α) 5)
    (i : Fin 5) (hi : chartDenominatorExponent α i = 0)
    (m : LaurentExponent) (hm : m i < 0) :
    (volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω)).coeff m = 0 := by
  obtain ⟨n, a, ha⟩ := clear_chart_form α hα ω
  have hinv : (AddMonoidAlgebra.single (-(n • chartDenominatorExponent α)) 1 : LaurentRing) *
      AddMonoidAlgebra.single (chartDenominatorExponent α) 1 ^ n = 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, one_mul]
    rfl
  have hc : volumeCoefficient (deRhamMap (intersectionToLaurent α) 5 ω) =
      (AddMonoidAlgebra.single (-(n • chartDenominatorExponent α)) 1 : LaurentRing) *
        polynomialToLaurent a := by
    rw [← ha, ← mul_assoc, hinv, one_mul]
  rw [hc, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  apply polynomialToLaurent_regular a i
  simpa [hi] using hm

universe v

private theorem deRhamMap_comp_eq_apply
    {K : Type*} [CommRing K] {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C) (hcomp : g.comp f = h)
    (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap g p (deRhamMap f p ω) = deRhamMap h p ω :=
  (LinearMap.congr_fun (deRhamMap_comp g f p) ω).symm.trans
    (congrArg (fun l ↦ deRhamMap l p ω) hcomp)

private theorem apply_map_comp_eq {K : Type*} [CommRing K]
    {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] {T : Type*}
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C) (hcomp : g.comp f = h)
    (p : ℕ) (ell : deRhamModule K C p → T) (ω : deRhamModule K A p) :
    ell (deRhamMap g p (deRhamMap f p ω)) = ell (deRhamMap h p ω) :=
  congrArg ell (deRhamMap_comp_eq_apply f g h hcomp p ω)

/-- Restricting a face form and then expanding agrees with expanding on the face. -/
theorem stdExpansion_face (j : Fin 6)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove)) 5) :
    stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) 5 ω) =
      (volumeCoefficient (deRhamMap (intersectionToLaurent (stdFullIndex ∘ j.succAbove)) 5 ω)).coeff := by
  have halg : (intersectionToLaurent stdFullIndex).comp
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j)) =
        intersectionToLaurent (stdFullIndex ∘ j.succAbove) :=
    AlgHom.ext (intersectionToLaurent_face j)
  exact apply_map_comp_eq
      (secRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j))
      (intersectionToLaurent stdFullIndex)
      (intersectionToLaurent (stdFullIndex ∘ j.succAbove)) halg 5
        (fun η ↦ (volumeCoefficient η).coeff) ω

private theorem homogeneousExponent_eq_zero (j : Fin 6) (i : Fin 5) (h : j ≠ i.succ) :
    homogeneousExponent j i = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    have hk : i ≠ k := fun hi ↦ h (congrArg Fin.succ hi.symm)
    simp [homogeneousExponent, hk]

private theorem positive_face_head (i : Fin 5) :
    (stdFullIndex ∘ i.succ.succAbove) 0 = (0 : Fin 6) :=
  Fin.succ_succAbove_zero i

private theorem positive_face_denominator (i : Fin 5) :
    chartDenominatorExponent (stdFullIndex ∘ i.succ.succAbove) i = 0 := by
  change (∑ r : Fin 4, homogeneousExponent (i.succ.succAbove r.succ)) i = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact homogeneousExponent_eq_zero _ i (Fin.succAbove_ne _ _)

/-- The five faces retaining `X₀` are regular in the omitted affine coordinate. -/
theorem stdExpansion_positive_face_regular (i : Fin 5)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ i.succ.succAbove)) 5)
    (m : LaurentExponent) (hm : m i < 0) :
    stdExpansion
      (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex i.succ) 5 ω) m = 0 := by
  exact (congrArg (fun f : LaurentCoefficients GenericField ↦ f m)
    (stdExpansion_face i.succ ω)).trans
      (chart_zero_form_regular _ (positive_face_head i) ω i (positive_face_denominator i) m hm)

theorem stdExpansion_positive_face_zero (i : Fin 5)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ i.succ.succAbove)) 5) :
    laurentResidue (K := GenericField) (stdExpansion
      (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex i.succ) 5 ω)) = 0 :=
  laurentResidue_eq_zero_of_regular i _ (stdExpansion_positive_face_regular i ω)

private def chartOneExponent : (Fin 5 →₀ ℕ) →+ LaurentExponent where
  toFun d := Fin.cons (-∑ i : Fin 5, (d i : ℤ)) (fun i ↦ d i.succ)
  map_zero' := by ext i; cases i using Fin.cases <;> simp
  map_add' d e := by
    ext i
    cases i using Fin.cases <;> simp [Finset.sum_add_distrib, add_comm]

private def chartOneEvaluation : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing where
  toRingHom := AddMonoidAlgebra.mapDomainRingHom GenericField chartOneExponent
  commutes' c := by
    change AddMonoidAlgebra.mapDomain chartOneExponent (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    rfl

private theorem chartOneEvaluation_monomial (d : Fin 5 →₀ ℕ) (c : GenericField) :
    chartOneEvaluation (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (chartOneExponent d) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem chartOneEvaluation_X_zero :
    chartOneEvaluation (MvPolynomial.X 0) = AddMonoidAlgebra.single (-Pi.single 0 1) 1 := by
  rw [MvPolynomial.X, chartOneEvaluation_monomial]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [chartOneExponent, Finsupp.single_apply]

private theorem chartOneEvaluation_X_succ (i : Fin 4) :
    chartOneEvaluation (MvPolynomial.X i.succ) =
      AddMonoidAlgebra.single (Pi.single i.succ 1 - Pi.single 0 1) 1 := by
  rw [MvPolynomial.X, chartOneEvaluation_monomial]
  congr 1
  ext j
  cases j using Fin.cases <;>
    simp [chartOneExponent, Finsupp.single_apply, Pi.single_apply, eq_comm]

private abbrev zeroFaceIndex : Fin 5 → Fin stdCover.m := stdFullIndex ∘ (0 : Fin 6).succAbove

private theorem intersectionToLaurent_chart_one :
    (intersectionToLaurent zeroFaceIndex).comp (chartToIntersection zeroFaceIndex) =
      chartOneEvaluation := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, intersectionToLaurent_chart_X zeroFaceIndex i]
  cases i using Fin.cases with
  | zero =>
    rw [chartOneEvaluation_X_zero]
    change ((homogeneousCoordinate ((1 : Fin 6).succAbove 0) *
      (homogeneousCoordinate 1)⁻¹ : LaurentRingˣ) : LaurentRing) = _
    rw [Fin.one_succAbove_zero]
    change (1 : LaurentRing) * AddMonoidAlgebra.single (-Pi.single 0 1) 1 = _
    exact one_mul _
  | succ i =>
    rw [chartOneEvaluation_X_succ]
    change ((homogeneousCoordinate ((1 : Fin 6).succAbove i.succ) *
      (homogeneousCoordinate 1)⁻¹ : LaurentRingˣ) : LaurentRing) = _
    rw [Fin.one_succAbove_succ]
    change (AddMonoidAlgebra.single (Pi.single i.succ 1) 1 : LaurentRing) *
      AddMonoidAlgebra.single (-Pi.single 0 1) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rfl

private theorem volumeCoefficient_map_polynomialVolume
    (f : MvPolynomial (Fin 5) GenericField →ₐ[GenericField] LaurentRing) :
    volumeCoefficient (deRhamMap f 5 polynomialVolume) =
      (Matrix.of fun i j : Fin 5 ↦ partialLinear j (f (MvPolynomial.X i))).det := by
  have hw : deRhamMap f 5 polynomialVolume = exteriorPower.ιMulti LaurentRing 5
      (fun i ↦ KaehlerDifferential.D GenericField LaurentRing (f (MvPolynomial.X i))) := by
    apply Subtype.ext
    change deRhamAlgMap f (ExteriorAlgebra.ιMulti _ 5
      (KaehlerDifferential.mvPolynomialBasis GenericField (Fin 5))) = _
    simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      deRhamAlgMap_ι, kaehlerMap_D]
  rw [hw, volumeCoefficient, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem chartOneEvaluation_jacobian :
    volumeCoefficient (deRhamMap chartOneEvaluation 5 polynomialVolume) =
      AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
  rw [volumeCoefficient_map_polynomialVolume]
  let J : Matrix (Fin 5) (Fin 5) LaurentRing :=
    Matrix.of fun i j ↦ partialLinear j (chartOneEvaluation (MvPolynomial.X i))
  change J.det = _
  have h0 (j : Fin 4) : J 0 j.succ = 0 := by
    simp [J, chartOneEvaluation_X_zero, partialLinear_single]
  have htail : J.submatrix Fin.succ Fin.succ =
      Matrix.diagonal (fun _ : Fin 4 ↦ (AddMonoidAlgebra.single (-Pi.single 0 1) 1 : LaurentRing)) := by
    ext i j
    simp only [J, Matrix.submatrix_apply, Matrix.of_apply, chartOneEvaluation_X_succ,
      partialLinear_single, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      have he : (Pi.single i.succ 1 - Pi.single 0 1 : LaurentExponent) -
          Pi.single i.succ 1 = -Pi.single 0 1 := by abel
      simp [he]
    · simp [h, eq_comm]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, h0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Fin.succAbove_zero, htail, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, AddMonoidAlgebra.single_pow, one_pow]
  change partialLinear 0 (chartOneEvaluation (MvPolynomial.X 0)) *
    AddMonoidAlgebra.single (4 • (-Pi.single 0 1 : LaurentExponent)) 1 = _
  rw [chartOneEvaluation_X_zero, partialLinear_single]
  simp only [Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_one]
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  · ext i
    by_cases h : i = 0
    · subst i
      norm_num
    · simp [h]
  · exact mul_one _

private def chartOneDenominator : LaurentExponent :=
  Fin.cons (-4) (fun _ ↦ 1)

private theorem chartOneDenominator_eval :
    chartOneEvaluation (dehomogPoly GenericField 5 (zeroFaceIndex 0)
      (simplexTailProd GenericField 5 zeroFaceIndex)) =
        AddMonoidAlgebra.single chartOneDenominator 1 := by
  have ht : dehomogPoly GenericField 5 (zeroFaceIndex 0)
      (simplexTailProd GenericField 5 zeroFaceIndex) =
        ∏ i : Fin 4, MvPolynomial.X i.succ := by
    change dehomogPoly GenericField 5 1 (∏ i : Fin 4, MvPolynomial.X i.succ.succ) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have h := dehomogPoly_X_succAbove GenericField 5 1 i.succ
    simpa only [Fin.one_succAbove_succ] using h
  rw [ht, map_prod]
  calc
    _ = ∏ i : Fin 4, (AddMonoidAlgebra.single
        (Pi.single i.succ 1 - Pi.single 0 1) 1 : LaurentRing) :=
      Finset.prod_congr rfl (fun i _ ↦ chartOneEvaluation_X_succ i)
    _ = AddMonoidAlgebra.single
        (∑ i : Fin 4, (Pi.single i.succ 1 - Pi.single 0 1 : LaurentExponent)) 1 :=
      product_monomials Finset.univ _
    _ = _ := by
      congr 1
      ext i
      cases i using Fin.cases with
      | zero => simp [chartOneDenominator]
      | succ i => simp [chartOneDenominator, Pi.single_apply]

private theorem chartOne_form_exponent (n : ℕ) (d : Fin 5 →₀ ℕ) :
    -(n • chartOneDenominator) + chartOneExponent d + Pi.single 0 (-6) =
      chartZeroExponent (d 0) (fun i ↦ (d i.succ : ℤ) - n) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [chartOneDenominator, chartOneExponent, chartZeroExponent,
      Fin.sum_univ_succ, Finset.sum_sub_distrib]
    ring
  | succ i => simp [chartOneDenominator, chartOneExponent, chartZeroExponent, sub_eq_add_neg, add_comm]

private theorem chartOne_monomial_expansion (n : ℕ) (d : Fin 5 →₀ ℕ) (c : GenericField) :
    ((AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
      chartOneEvaluation (MvPolynomial.monomial d c) *
        AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1)).coeff =
      chartZeroExpansion (K := GenericField)
        (Finsupp.single (d 0, fun i : Fin 4 ↦ (d i.succ : ℤ) - n) c) := by
  rw [chartOneEvaluation_monomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, chartOne_form_exponent]
  simp [chartZeroExpansion]

private theorem chartOne_polynomial_expansion (n : ℕ) (a : MvPolynomial (Fin 5) GenericField) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      ((AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
        chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1)).coeff =
          chartZeroExpansion (K := GenericField) f := by
  refine ⟨∑ d ∈ a.support,
    Finsupp.single (d 0, fun i : Fin 4 ↦ (d i.succ : ℤ) - n) (a.coeff d), ?_⟩
  conv_lhs =>
    rw [a.as_sum, map_sum, Finset.mul_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact chartOne_monomial_expansion n d (a.coeff d)

private theorem clear_chart_one_form
    (ω : deRhamSec sP5 (stdCover.inter zeroFaceIndex) 5) :
    ∃ (n : ℕ) (a : MvPolynomial (Fin 5) GenericField),
      (AddMonoidAlgebra.single chartOneDenominator 1 : LaurentRing) ^ n *
        volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω) =
          chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
  obtain ⟨n, η, hη⟩ := (chartToIntersection_isAlgLocAway zeroFaceIndex).deRham_surj 5 ω
  obtain ⟨a, rfl⟩ := exists_polynomialVolume_smul η
  refine ⟨n, a, ?_⟩
  have h := clear_coefficients (chartToIntersection zeroFaceIndex)
    (intersectionToLaurent zeroFaceIndex) chartOneEvaluation intersectionToLaurent_chart_one
    5 volumeCoefficient
    (dehomogPoly GenericField 5 (zeroFaceIndex 0) (simplexTailProd GenericField 5 zeroFaceIndex))
    a n ω polynomialVolume hη
  rw [chartOneDenominator_eval, chartOneEvaluation_jacobian] at h
  exact h

private theorem chart_one_form_expansion
    (ω : deRhamSec sP5 (stdCover.inter zeroFaceIndex) 5) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      (volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω)).coeff =
        chartZeroExpansion (K := GenericField) f := by
  obtain ⟨n, a, ha⟩ := clear_chart_one_form ω
  have hinv : (AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
      AddMonoidAlgebra.single chartOneDenominator 1 ^ n = 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, one_mul]
    rfl
  have hc : volumeCoefficient (deRhamMap (intersectionToLaurent zeroFaceIndex) 5 ω) =
      (AddMonoidAlgebra.single (-(n • chartOneDenominator)) 1 : LaurentRing) *
        chartOneEvaluation a * AddMonoidAlgebra.single (Pi.single 0 (-6)) (-1) := by
    rw [mul_assoc, ← ha, ← mul_assoc, hinv, one_mul]
  obtain ⟨f, hf⟩ := chartOne_polynomial_expansion n a
  exact ⟨f, (congrArg AddMonoidAlgebra.coeff hc).trans hf⟩

/-- The omitted-`X₀` face has exactly the prescribed chart-change expansion. -/
theorem stdExpansion_zero_face_chartZero
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ (0 : Fin 6).succAbove)) 5) :
    ∃ f : (ℕ × (Fin 4 → ℤ)) →₀ GenericField,
      stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex 0) 5 ω) =
        chartZeroExpansion (K := GenericField) f := by
  obtain ⟨f, hf⟩ := chart_one_form_expansion ω
  exact ⟨f, (stdExpansion_face 0 ω).trans hf⟩

theorem stdExpansion_zero_face_zero
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ (0 : Fin 6).succAbove)) 5) :
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex 0) 5 ω)) = 0 := by
  obtain ⟨f, hf⟩ := stdExpansion_zero_face_chartZero ω
  rw [hf]
  exact laurentResidue_chartZeroExpansion f

/-- The coefficient residue vanishes on restrictions from all six faces. -/
theorem stdExpansion_face_zero : ∀ (j : Fin 6)
    (ω : deRhamSec sP5 (stdCover.inter (stdFullIndex ∘ j.succAbove)) 5),
    laurentResidue (K := GenericField)
      (stdExpansion (deRhamSecRes sP5 (opensInter_le_face stdCover.open_ stdFullIndex j) 5 ω)) = 0 :=
  Fin.cases stdExpansion_zero_face_zero stdExpansion_positive_face_zero

private def sealLocalData {K : Type*} [Field K] [CharZero K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (α : Fin 6 → Fin U.m)
    (expand : deRhamSec sX (U.inter α) 5 →ₗ[K] LaurentCoefficients K)
    (hH : ∀ η : deRhamSec sX (U.inter α) 4,
      laurentResidue (K := K) (expand (deRhamDiff K _ 4 η)) = 0)
    (hV : ∀ (j : Fin 6) (η : deRhamSec sX (U.inter (α ∘ j.succAbove)) 5),
      laurentResidue (K := K)
        (expand (deRhamSecRes sX (opensInter_le_face U.open_ α j) 5 η)) = 0) :
    LocalResidueData sX U α :=
  ⟨expand, hH, hV⟩

/-- The frozen geometric expansion, with all seven boundary obligations discharged. -/
def stdResidueLocalData : QcrGysinBTStdResidue.StdResidueLocalData :=
  sealLocalData sP5 stdCover stdFullIndex stdExpansion stdExpansion_exact_zero stdExpansion_face_zero

open QcrGysinBT QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module traceP5
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] projectiveCurveSupportExcision projectiveExcisionTrace

/-- The concrete five-variable standard projective residue. -/
def projStdResidue : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  projStdResidueOf stdResidueLocalData

theorem projStdResidue_flag_ne_zero : projStdResidue (traceP5.symm 1) ≠ 0 :=
  projStdResidueOf_flag_ne_zero stdResidueLocalData normalizedStdCocycle
    normalizedStdCocycle_closed normalizedStdCocycle_residue

theorem exists_unit_projectiveExcisionTrace_eq_projStdResidue :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  exists_unit_projectiveExcisionTrace_eq_projStdResidueOf stdResidueLocalData
    normalizedStdCocycle normalizedStdCocycle_closed normalizedStdCocycle_residue

/-- Transport the concrete residue along the inverse coordinate-change pullback. -/
def projChangedStdResidue : H_dR sP5 hP5 10 →ₗ[GenericField] GenericField :=
  projChangedStdResidueOf stdResidueLocalData

theorem projStdResidue_normalized_class :
    projStdResidue (stdAltClass normalizedStdCocycle normalizedStdCocycle_closed) = 1 :=
  (projStdResidueOf_eval_alt stdResidueLocalData normalizedStdCocycle
    normalizedStdCocycle_closed).trans normalizedStdCocycle_residue

theorem projChangedStdResidue_flag_ne_zero :
    projChangedStdResidue (traceP5.symm 1) ≠ 0 := by
  intro hz
  let z := stdAltClass normalizedStdCocycle normalizedStdCocycle_closed
  have hval : projChangedStdResidue (QcrGysinBT.projChangeTopEquiv z) = 1 :=
    (congrArg projStdResidue (QcrGysinBT.projChangeTopEquiv.symm_apply_apply z)).trans
      projStdResidue_normalized_class
  have h := QcrGysinBTProjectiveResidue.scalarFunctional_eq_mul_traceP5 projChangedStdResidue
    (QcrGysinBT.projChangeTopEquiv z)
  rw [hval, hz, zero_mul] at h
  exact one_ne_zero h

theorem exists_unit_projectiveExcisionTrace_eq_projChangedStdResidue :
    ∃ c : GenericFieldˣ, ∀ z : ExcisionSupport,
      projectiveExcisionTrace z = (c : GenericField) •
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projChangedStdResidue
          (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
            (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
            ((projectiveCurveSupportExcision 12).symm z)) :=
  QcrGysinBTProjectiveResidue.exists_unit_projectiveExcisionTrace_eq_scalarFunctional
    projChangedStdResidue projChangedStdResidue_flag_ne_zero

end QcrGysinBTStdSeal

end

end
