import Proposal.QcrGysinBTDivisorRoof
import Proposal.QcrGysinBTGlobalOuterMV
import Proposal.QcrGysinBTCoherentDivisorRepSeal
import Proposal.QcrGysinBTCoherentOverlapLift

/-!
# Mayer–Vietoris connecting bridge, concrete transports, and scalar reduction

Defines the global ambient pushforward, verifies the source condition, builds
the concrete supported-excision transports for the curve overlap and global
curve support, and proves the conditional scalar reduction for the
Mayer–Vietoris connecting comparison.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrGysinBT QcrGysinBTFinal QcrGysinBinding
open QcrGysinBTNormalCup QcrGysinBTGlobalBridge
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTCurveMVSign QcrGysinBTMVSourceFactor
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L sAmbientXL ambientToProjective
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup
attribute [local irreducible] H_dR_support_to_H_dR H_dR_support_equiv H_dR_equiv
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] ambientIncidenceClass
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] δ_MV monicMayerVietorisConnecting
attribute [local irreducible] curveToMonicSupportEnlarge
attribute [local irreducible] QcrGysinBTDivisorRoofClose.curveSupportExcision
attribute [local irreducible] QcrGysinBTDivisorRoofClose.monicSupportEnlarge

section ConnectingBridge

namespace QcrGysinBTMVConnectingBridge

/-- The curve-supported degree-ten target of the global curve pushforward. -/
abbrev CurveGlobalSupport :=
  H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10

/-- Canonical transport from the actual curve overlap to the roof's divisor vertex. -/
def curveOverlapToRoof
    (x : QcrGysinBTOverlapDivisorBridge.CurveOverlapSupport QcrGysinBTCoherentEnlarge.hOff) :
    QcrGysinBTDivisorRoofClose.fixedCube.d.DivisorClass 9 :=
  QcrGysinBTCoherentEnlarge.curveOverlapSupportEquiv x

/-- The sealed roof naturality law after passing to ambient cohomology.
The right-hand side still requires comparison with `δ_MV (divisorAndEnlarge x)`. -/
abbrev roof_forget_mv_natural
    (x : QcrGysinBTOverlapDivisorBridge.CurveOverlapSupport QcrGysinBTCoherentEnlarge.hOff) :=
  congrArg forgetSupport_monicComplementEquiv
    (QcrGysinBTDivisorRoofClose.supportedDivisorGysin_mv_natural_monic (curveOverlapToRoof x))

/-- Divisor pushforward followed by forgetting the incidence support. -/
def ambientDivisorGysin : CurveGlobalSupport →ₗ[GenericField]
    H_dR sAmbientP5L hAmbientP5L 12 :=
  (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
    rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12).comp
    gysinX_L_support

/-- The ambient global map associated to a specified curve Gysin map. -/
def G_of_curveGysin
    (G_X : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport) :
    H_dR curveToK hCurve 4 →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12 :=
  ambientDivisorGysin.comp G_X

attribute [local irreducible] ambientDivisorGysin G_of_curveGysin

/-- Forgetting the monic supported boundary is exactly the definition of `δ_MV`.
There is no additional sign at this endpoint. -/
theorem monicMayerVietorisConnecting_forget (x : MonicOverlapSupport) :
    forgetSupport_monicComplementEquiv (monicMayerVietorisConnecting x) = δ_MV x := by
  simp only [δ_MV, LinearMap.comp_apply, LinearEquiv.coe_coe]

private theorem monicForget_apply
    (z : H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12) :
    forgetSupport_monicComplementEquiv z =
      H_dR_support_to_H_dR (j := monicComplementUnion.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 z := rfl

attribute [local irreducible] forgetSupport_monicComplementEquiv

/-- The global ambient map is also the forgetful image of monic enlargement. -/
theorem ambientDivisorGysin_eq_monic (z : CurveGlobalSupport) :
    forgetSupport_monicComplementEquiv
      (curveToMonicSupportEnlarge (gysinX_L_support z)) = ambientDivisorGysin z := by
  unfold ambientDivisorGysin
  rw [LinearMap.comp_apply, monicForget_apply]
  exact curveToMonicSupportEnlarge_forget _

/-- The curve suspension contributes the negative inverse multiplier. -/
theorem curveMVSign_inverse_val : (curveMVSign⁻¹ : GenericField) = -1 := by
  simp only [curveMVSign, Units.val_neg, Units.val_one, inv_neg, inv_one]

/-- The source condition, in the expanded form used by `GlobalSourceSealData`. -/
theorem ambientDivisorGysin_of_curveGysin_source
    (G_X : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport)
    (hsource_X : ∀ α : H_dR sX hX 4,
      incidenceSupportedCup α = G_X (H_dR_pullback curveToX_comp_sX hCurve hX 4 α)) :
    ∀ α : H_dR sX hX 4, ambientIncidenceClass α =
      G_of_curveGysin G_X (H_dR_pullback curveToX_comp_sX hCurve hX 4 α) := by
  intro α
  unfold G_of_curveGysin
  rw [LinearMap.comp_apply, ← hsource_X α]
  unfold ambientIncidenceClass ambientDivisorGysin
  apply congrArg (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
    (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12)
  apply LinearMap.congr_fun
  rfl

end QcrGysinBTMVConnectingBridge

end ConnectingBridge

section ConnectingEnd

namespace QcrGysinBTMVConnectingEnd

open QcrGysinBTMVConnectingBridge
open QcrGysinBTDivisorRoofClose
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlarge

/-- The sealed enlargement has the canonical forgetful image. -/
theorem monicSupportEnlarge_forget
    (z : H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12) :
    forgetSupport_monicComplementEquiv (monicSupportEnlarge z) =
      H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z := by
  rw [monicSupportEnlarge_eq]
  exact curveToMonicSupportEnlarge_forget z

open QcrGysinBTGlobalOuterMVConcrete QcrGysinBTCurveCoverMV

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem

private theorem curveOverlapOff_image :
    X₀₁.ι ''ᵁ curveOverlapOff = U_C ⊓ X₀₁ := by
  exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).trans
    ((congrArg (· ⊓ U_C) (Scheme.Opens.opensRange_ι X₀₁)).trans (inf_comm _ _))

private def overlapOffIso : curveOverlapOff.toScheme ≅ (U_C ⊓ X₀₁).toScheme :=
  regularImmersionNestedOpenIso X₀₁ (U_C ⊓ X₀₁) curveOverlapOff curveOverlapOff_image

private abbrev concreteOverlapOpen :=
  systemLeft concreteCoverSystem (1, 0) (0, 1) ⊓
    systemRight concreteCoverSystem (1, 0) (0, 1)
private abbrev concreteOverlapOffOpen :=
  systemLeft concreteComplementCoverSystem (1, 0) (0, 1) ⊓
    systemRight concreteComplementCoverSystem (1, 0) (0, 1)

private def concreteOverlapIso : concreteOverlapOpen.toScheme ≅ X₀₁.toScheme :=
  systemOverlapIso concreteCoverSystem (1, 0) (0, 1)

private def concreteOverlapOffIso :
    concreteOverlapOffOpen.toScheme ≅ curveOverlapOff.toScheme :=
  (systemOverlapIso concreteComplementCoverSystem (1, 0) (0, 1)).trans overlapOffIso.symm

private theorem concreteOverlapIso_fac :
    concreteOverlapIso.hom ≫ X₀₁.ι = concreteOverlapOpen.ι ≫ N_X.ι :=
  systemOverlapIso_fac concreteCoverSystem (1, 0) (0, 1)

private theorem overlapOffIso_inv_fac :
    overlapOffIso.inv ≫ curveOverlapOff.ι ≫ X₀₁.ι = (U_C ⊓ X₀₁).ι := by
  rw [← regularImmersionNestedOpenIso_fac X₀₁ (U_C ⊓ X₀₁)
    curveOverlapOff curveOverlapOff_image]
  exact overlapOffIso.inv_hom_id_assoc _

private theorem concreteOverlapOffIso_fac :
    concreteOverlapOffIso.hom ≫ curveOverlapOff.ι ≫ X₀₁.ι =
      concreteOverlapOffOpen.ι ≫ (U_C ⊓ N_X).ι := by
  change ((systemOverlapIso concreteComplementCoverSystem (1, 0) (0, 1)).hom ≫
    overlapOffIso.inv) ≫ curveOverlapOff.ι ≫ X₀₁.ι = _
  erw [Category.assoc, overlapOffIso_inv_fac]
  exact systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1)

private theorem concreteOverlap_square :
    concreteOverlapOffIso.hom ≫ curveOverlapOff.ι =
      concreteSupportExcisionMap.jUV ≫ concreteOverlapIso.hom := by
  apply (cancel_mono X₀₁.ι).mp
  erw [Category.assoc, concreteOverlapOffIso_fac, Category.assoc,
    concreteOverlapIso_fac]
  change _ =
    ((systemOverlapIso concreteComplementCoverSystem (1, 0) (0, 1)).hom ≫
      ambientXL.homOfLE _ ≫ concreteOverlapIso.inv) ≫ concreteOverlapOpen.ι ≫ N_X.ι
  simp only [Category.assoc]
  rw [← concreteOverlapIso_fac, concreteOverlapIso.inv_hom_id_assoc,
    Scheme.homOfLE_ι]
  exact (systemOverlapIso_fac concreteComplementCoverSystem (1, 0) (0, 1)).symm

private theorem concreteOverlapIso_over :
    concreteOverlapIso.hom ≫ X₀₁.ι ≫ sAmbientXL =
      concreteOverlapOpen.ι ≫ N_X.ι ≫ sAmbientXL := by
  simpa only [Category.assoc] using
    congrArg (· ≫ sAmbientXL) concreteOverlapIso_fac

private theorem concreteOverlapOffIso_over :
    concreteOverlapOffIso.hom ≫ curveOverlapOff.ι ≫ X₀₁.ι ≫ sAmbientXL =
      concreteOverlapOffOpen.ι ≫ (U_C ⊓ N_X).ι ≫ sAmbientXL := by
  simpa only [Category.assoc] using
    congrArg (· ≫ sAmbientXL) concreteOverlapOffIso_fac

/-- The actual overlap support transported to the concrete nested-open MV model. -/
def curveOverlapToConcrete :
    CurveOverlapSupport hOff ≃ₗ[GenericField] concreteSupportExcisionMap.OverlapClass 9 :=
  H_dR_support_iso concreteSupportExcisionMap.overUV rfl
    concreteOverlapIso concreteOverlapOffIso
    concreteOverlapIso_over concreteOverlapOffIso_over concreteOverlap_square
    _ overlapAmbientCover _ hOff 9

private theorem projectionNeighbourhood_preimage :
    ambientToProjective ⁻¹ᵁ projectiveProjectionNeighbourhood = N_X := by
  change (ambientToProjective ⁻¹ᵁ ⨆ a : Fin 2, projectionAmbientOpen a) = _
  simp_rw [Scheme.Hom.preimage_iSup, ← X_eq_preimage]
  exact le_antisymm
    (iSup_le (Fin.cases le_sup_left (Fin.cases le_sup_right (fun i => Fin.elim0 i))))
    (sup_le (le_iSup _ 0) (le_iSup _ 1))

private theorem curveComplement_sup_projection : U_C ⊔ N_X = ⊤ := by
  rw [← ambientToProjective_preimage_curveComplement, ← projectionNeighbourhood_preimage,
    ← Scheme.Hom.preimage_sup, projectiveCurveComplement_sup_projectionNeighbourhood,
    Scheme.Hom.preimage_top]

/-- Excision of global curve support into the concrete union vertex. -/
def curveGlobalToConcrete :
    CurveGlobalSupport ≃ₗ[GenericField] concreteSupportExcisionMap.GlobalClass 10 :=
  H_dR_support_excision sAmbientXL curveComplement_sup_projection hAmbient hUC _ _ 10

/-- The positive concrete boundary, with its actual overlap source. -/
def concreteCurveBoundary : CurveOverlapSupport hOff →ₗ[GenericField]
    concreteSupportExcisionMap.GlobalClass 10 :=
  (supportedMayerVietorisConnecting concreteSupportExcisionMap
    (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
    (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) 9).comp
      curveOverlapToConcrete.toLinearMap

end QcrGysinBTMVConnectingEnd

end ConnectingEnd

section ConnectingSeal

namespace QcrGysinBTMVConnectingSeal

open QcrGysinBTMVConnectingBridge QcrGysinBTMVConnectingEnd
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlarge

attribute [local irreducible] ambientDivisorGysin G_of_curveGysin
attribute [local irreducible] curveGlobalToConcrete concreteCurveBoundary divisorAndEnlarge

/-- Lift the positive concrete boundary by the specified global excision equivalence. -/
def concreteBoundaryLift : CurveOverlapSupport hOff →ₗ[GenericField] CurveGlobalSupport :=
  curveGlobalToConcrete.symm.toLinearMap.comp concreteCurveBoundary

/-- A concrete MV compatibility determines the global supported class, including
its scalar, because the given global excision map is injective. -/
theorem curveGysin_overlap_eq_boundaryLift
    (u : GenericField)
    (G_X : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport)
    (G_overlap : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff)
    (hmv : ∀ θ : OverlapSource,
      curveGlobalToConcrete (G_X (curveOverlapClass θ)) =
        u • concreteCurveBoundary (G_overlap θ))
    (θ : OverlapSource) :
    G_X (curveOverlapClass θ) = u • concreteBoundaryLift (G_overlap θ) := by
  apply curveGlobalToConcrete.injective
  simpa only [map_smul, concreteBoundaryLift, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hmv θ

/-- Conditional scalar reduction. The geometric comparison is retained as
`hboundary`; it is not proved by this reduction. -/
theorem ambientDivisorGysin_of_curveGysin_mv_scalar_of_boundary_comparison
    (hboundary : ∀ x : CurveOverlapSupport hOff,
      ambientDivisorGysin (concreteBoundaryLift x) = δ_MV (divisorAndEnlarge x))
    (u : GenericField)
    (G_X : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport)
    (G_overlap : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff)
    (hmv : ∀ θ : OverlapSource,
      curveGlobalToConcrete (G_X (curveOverlapClass θ)) =
        u • concreteCurveBoundary (G_overlap θ))
    (θ : OverlapSource) :
    G_of_curveGysin G_X (curveOverlapClass θ) =
      u • δ_MV (divisorAndEnlarge (G_overlap θ)) := by
  simpa only [G_of_curveGysin, LinearMap.comp_apply, map_smul, hboundary] using
    congrArg ambientDivisorGysin (curveGysin_overlap_eq_boundaryLift u G_X G_overlap hmv θ)

/-- The same conditional reduction at the verified inverse curve sign. -/
theorem ambientDivisorGysin_of_curveGysin_mv_of_boundary_comparison
    (hboundary : ∀ x : CurveOverlapSupport hOff,
      ambientDivisorGysin (concreteBoundaryLift x) = δ_MV (divisorAndEnlarge x))
    (G_X : H_dR curveToK hCurve 4 →ₗ[GenericField] CurveGlobalSupport)
    (G_overlap : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff)
    (hmv : ∀ θ : OverlapSource,
      curveGlobalToConcrete (G_X (curveOverlapClass θ)) =
        (curveMVSign⁻¹ : GenericField) • concreteCurveBoundary (G_overlap θ))
    (θ : OverlapSource) :
    G_of_curveGysin G_X (curveOverlapClass θ) =
      (curveMVSign⁻¹ : GenericField) • δ_MV (divisorAndEnlarge (G_overlap θ)) :=
  ambientDivisorGysin_of_curveGysin_mv_scalar_of_boundary_comparison
    hboundary (curveMVSign⁻¹ : GenericField) G_X G_overlap hmv θ

end QcrGysinBTMVConnectingSeal

end ConnectingSeal
